/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Subpath
public import TruthMines.Core.AlgebraicTopology.CoveringClassification.DeckGroup

/-!
# Semilocally simply connected spaces, subgroup coverings, and the universal cover

This file defines `SemilocallySimplyConnectedSpace` and constructs, for any
locally path-connected, semilocally simply connected space `X`, basepoint `x₀ : X`,
and subgroup `H ≤ FundamentalGroup X x₀`, the canonical covering space
`SubgroupCover X x₀ H → X` realizing `H` (Hatcher, Prop. 1.36 & Thm. 1.38;
Munkres, Thm. 82.1). When `X` is not path-connected, `SubgroupCover X x₀ H` (and
`UniversalCover X x₀`) covers the path component of `x₀` with empty fibers outside it.

## Main definitions and results

* `SemilocallySimplyConnectedSpace`: every point `x` has a neighborhood `U` in which every
  loop based at `x` inside `U` is null-homotopic in the ambient space.
* `LocallyContractibleSpace.toSemilocallySimplyConnectedSpace`: every locally
  contractible space is semilocally simply connected.
* `SubgroupCover X x₀ H`: quotient of `Σ x : X, Path.Homotopic.Quotient x₀ x` by
  `⟨x, γ₁⟩ ≈ ⟨x, γ₂⟩ ↔ γ₁.trans γ₂.symm ∈ H`, living in the same universe as `X`.
* `SubgroupCover.isCoveringMap_proj`: `SubgroupCover.proj` is a covering map.
* `SubgroupCover.pathConnectedSpace` and `SubgroupCover.locallyPathConnectedSpace`.
* `SubgroupCover.range_mapOfEq_proj`: the induced fundamental group image is `H`
  (Hatcher, Prop. 1.36; Munkres, Thm. 82.1).
* `UniversalCover X x₀ := SubgroupCover X x₀ ⊥` and `UniversalCover.simplyConnectedSpace`
  (Hatcher, §1.3, pp. 63–65).
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.AlgebraicTopology.CoveringClassification

open Function Topology unitInterval

noncomputable section

section SemilocallySimplyConnected

/-- A topological space is **semilocally simply connected** if every point has a neighborhood `U`
such that every loop based at `x` inside `U` is null-homotopic in `X`. -/
class SemilocallySimplyConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  semilocally_simply_connected :
    ∀ x : X, ∃ U ∈ 𝓝 x, ∀ γ : Path x x, Set.range γ ⊆ U → Path.Homotopic γ (Path.refl x)

/-- Every locally contractible space (in Mathlib's classical sense `LocallyContractibleSpace`)
is semilocally simply connected. -/
theorem LocallyContractibleSpace.toSemilocallySimplyConnectedSpace
    {X : Type*} [TopologicalSpace X] (h : LocallyContractibleSpace X) :
    SemilocallySimplyConnectedSpace X where
  semilocally_simply_connected x := by
    obtain ⟨V, hVsub, hVnhds, ⟨y₀, ⟨F⟩⟩⟩ := h x Set.univ Filter.univ_mem
    refine ⟨V, hVnhds, fun γ hγ => ?_⟩
    have hxV : x ∈ V := mem_of_mem_nhds hVnhds
    let γV : Path (⟨x, hxV⟩ : V) ⟨x, hxV⟩ :=
      { toFun := fun t => ⟨γ t, hγ ⟨t, rfl⟩⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    let F_X : ContinuousMap.Homotopy
        (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))
        (ContinuousMap.const V y₀.1) :=
      { toFun := fun p => (F p).1
        continuous_toFun := continuous_subtype_val.comp F.continuous
        map_zero_left := fun v => congrArg Subtype.val (F.map_zero_left v)
        map_one_left := fun v => congrArg Subtype.val (F.map_one_left v) }
    have hcomm := Path.Homotopic.map_trans_evalAt F_X γV
    have hmap_inc : γV.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)).continuous = γ := by
      ext t; rfl
    have hmap_const : γV.map (ContinuousMap.const V y₀.1).continuous = Path.refl y₀.1 := by
      ext t; rfl
    rw [hmap_inc, hmap_const] at hcomm
    let p : Path x y₀.1 := F_X.evalAt ⟨x, hxV⟩
    have hcomm' : (γ.trans p).Homotopic (p.trans (Path.refl y₀.1)) := hcomm
    have hq : Path.Homotopic.Quotient.mk (γ.trans p) =
        Path.Homotopic.Quotient.mk (p.trans (Path.refl y₀.1)) :=
      Path.Homotopic.Quotient.eq.mpr hcomm'
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at hq
    have hq3 := congrArg (fun q => q.trans (Path.Homotopic.Quotient.mk p).symm) hq
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
      ← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq] at hq3
    exact hq3

/-- An open set `U ⊆ X` is **elementary** if it is path-connected and any two paths in `U`
with the same endpoints are homotopic in `X`. -/
def IsElementaryOpen {X : Type*} [TopologicalSpace X] (U : Set X) : Prop :=
  IsOpen U ∧ IsPathConnected U ∧
    ∀ {y z : X} (γ₁ γ₂ : Path y z), Set.range γ₁ ⊆ U → Set.range γ₂ ⊆ U → Path.Homotopic γ₁ γ₂

theorem IsElementaryOpen.mono_open_pathConnected {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsElementaryOpen U) (hVU : V ⊆ U)
    (hVopen : IsOpen V) (hVpc : IsPathConnected V) : IsElementaryOpen V :=
  ⟨hVopen, hVpc, fun γ₁ γ₂ h₁ h₂ => hU.2.2 γ₁ γ₂ (h₁.trans hVU) (h₂.trans hVU)⟩

/-- In a locally path-connected, semilocally simply connected space, every neighborhood of a point
contains an elementary open neighborhood. -/
theorem exists_isElementaryOpen_subset {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    {x : X} {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ U : Set X, IsElementaryOpen U ∧ x ∈ U ∧ U ⊆ W := by
  obtain ⟨V, hVnhds, hVnull⟩ := SemilocallySimplyConnectedSpace.semilocally_simply_connected x
  obtain ⟨U, ⟨hUopen, hxU, hUpc⟩, hUsub⟩ :=
    (isOpen_isPathConnected_basis x).mem_iff.mp (Filter.inter_mem hVnhds hW)
  refine ⟨U, ⟨hUopen, hUpc, fun {y z} γ₁ γ₂ h₁ h₂ => ?_⟩, hxU, hUsub.trans Set.inter_subset_right⟩
  have hyU : y ∈ U := h₁ ⟨0, γ₁.source⟩
  obtain ⟨δ, hδ⟩ := hUpc.joinedIn x hxU y hyU
  have hloop_range : Set.range (δ.trans ((γ₁.trans γ₂.symm).trans δ.symm)) ⊆ V := by
    rintro _ ⟨t, rfl⟩
    apply (hUsub (?_ : _ ∈ U)).1
    rw [Path.trans_apply]
    split_ifs with ht1
    · exact hδ _
    · rw [Path.trans_apply]
      split_ifs with ht2
      · rw [Path.trans_apply]
        split_ifs with ht3
        · exact h₁ ⟨_, rfl⟩
        · exact h₂ ⟨_, rfl⟩
      · exact hδ _
  have hnull := hVnull (δ.trans ((γ₁.trans γ₂.symm).trans δ.symm)) hloop_range
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at hnull
  have h1 := congrArg (fun p => (Path.Homotopic.Quotient.mk δ).symm.trans
    (p.trans (Path.Homotopic.Quotient.mk δ))) hnull
  rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans] at h1
  have hq : (Path.Homotopic.Quotient.mk γ₁).trans (Path.Homotopic.Quotient.mk γ₂).symm =
      Path.Homotopic.Quotient.refl y := by
    calc (Path.Homotopic.Quotient.mk γ₁).trans (Path.Homotopic.Quotient.mk γ₂).symm
        = (Path.Homotopic.Quotient.refl y).trans
            (((Path.Homotopic.Quotient.mk γ₁).trans (Path.Homotopic.Quotient.mk γ₂).symm).trans
              (Path.Homotopic.Quotient.refl y)) := by
            rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
      _ = ((Path.Homotopic.Quotient.mk δ).symm.trans (Path.Homotopic.Quotient.mk δ)).trans
            (((Path.Homotopic.Quotient.mk γ₁).trans (Path.Homotopic.Quotient.mk γ₂).symm).trans
              ((Path.Homotopic.Quotient.mk δ).symm.trans (Path.Homotopic.Quotient.mk δ))) := by
            rw [Path.Homotopic.Quotient.symm_trans]
      _ = (Path.Homotopic.Quotient.mk δ).symm.trans
            (((Path.Homotopic.Quotient.mk δ).trans
              (((Path.Homotopic.Quotient.mk γ₁).trans (Path.Homotopic.Quotient.mk γ₂).symm).trans
                (Path.Homotopic.Quotient.mk δ).symm)).trans
              (Path.Homotopic.Quotient.mk δ)) := by
            simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = Path.Homotopic.Quotient.refl y := h1
  have hq2 := congrArg (fun p => p.trans (Path.Homotopic.Quotient.mk γ₂)) hq
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at hq2
  exact Path.Homotopic.Quotient.eq.mp hq2

end SemilocallySimplyConnected

section SubgroupCoverDef

universe u

variable {X : Type u} [TopologicalSpace X] (x₀ : X) (H : Subgroup (FundamentalGroup X x₀))

/-- The equivalence relation on endpoint-labeled path homotopy classes `(x, [γ])` defining
the covering space associated to `H ≤ π₁(X, x₀)`. -/
def subgroupCoverSetoid (X : Type u) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    Setoid (Σ x : X, Path.Homotopic.Quotient x₀ x) where
  r p q := ∃ h : p.1 = q.1,
    FundamentalGroup.fromPath (p.2.trans (q.2.cast rfl h).symm) ∈ H
  iseqv :=
    { refl := fun ⟨x, γ⟩ => ⟨rfl, by
        rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.trans_symm]
        exact H.one_mem⟩
      symm := by
        rintro ⟨x, γ₁⟩ ⟨y, γ₂⟩ ⟨hxy, h⟩
        dsimp only at hxy h
        subst hxy
        refine ⟨rfl, ?_⟩
        rw [Path.Homotopic.Quotient.cast_rfl_rfl] at h ⊢
        have hinv := H.inv_mem h
        rw [FundamentalGroup.inv_def] at hinv
        have hEq : (γ₁.trans γ₂.symm).symm = γ₂.trans γ₁.symm := by
          let p : Quiver.Hom (FundamentalGroupoid.mk x₀) (FundamentalGroupoid.mk x) := γ₁
          let q : Quiver.Hom (FundamentalGroupoid.mk x₀) (FundamentalGroupoid.mk x) := γ₂
          change CategoryTheory.Groupoid.inv (CategoryTheory.CategoryStruct.comp p (CategoryTheory.Groupoid.inv q)) =
            CategoryTheory.CategoryStruct.comp q (CategoryTheory.Groupoid.inv p)
          simp only [CategoryTheory.Groupoid.inv_eq_inv, CategoryTheory.IsIso.inv_comp,
            CategoryTheory.IsIso.inv_inv]
        simpa [hEq] using hinv
      trans := by
        intro p q r hpq hqr
        rcases p with ⟨x, γ₁⟩
        rcases q with ⟨y, γ₂⟩
        rcases r with ⟨z, γ₃⟩
        rcases hpq with ⟨hxy, h₁₂⟩
        rcases hqr with ⟨hyz, h₂₃⟩
        dsimp only at hxy hyz h₁₂ h₂₃
        subst hxy
        subst hyz
        refine ⟨rfl, ?_⟩
        rw [Path.Homotopic.Quotient.cast_rfl_rfl] at h₁₂ h₂₃ ⊢
        have hmul := H.mul_mem h₂₃ h₁₂
        rw [FundamentalGroup.mul_def] at hmul
        have hsimp : (γ₁.trans γ₂.symm).trans (γ₂.trans γ₃.symm) = γ₁.trans γ₃.symm := by
          rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc γ₂.symm γ₂ γ₃.symm,
            Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
        simpa [hsimp] using hmul }

/-- The canonical covering space of `(X, x₀)` corresponding to a subgroup `H ≤ π₁(X, x₀)`,
living in the same universe as `X`. -/
def SubgroupCover (X : Type u) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : Type u :=
  Quotient (subgroupCoverSetoid X x₀ H)

namespace SubgroupCover

variable {x₀ H}

/-- Constructor sending `(x, [γ])` to its class in `SubgroupCover X x₀ H`. -/
def mk (x : X) (γ : Path.Homotopic.Quotient x₀ x) : SubgroupCover X x₀ H :=
  Quotient.mk (subgroupCoverSetoid X x₀ H) ⟨x, γ⟩

/-- Induction principle for `SubgroupCover X x₀ H` in terms of `SubgroupCover.mk`. -/
theorem ind {motive : SubgroupCover X x₀ H → Prop}
    (h : ∀ (x : X) (γ : Path.Homotopic.Quotient x₀ x), motive (mk x γ))
    (q : SubgroupCover X x₀ H) : motive q :=
  Quotient.inductionOn q fun ⟨x, γ⟩ => h x γ

/-- The distinguished basepoint `[(x₀, refl x₀)]` in `SubgroupCover X x₀ H`. -/
def basepoint (X : Type u) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : SubgroupCover X x₀ H :=
  mk x₀ (Path.Homotopic.Quotient.refl x₀)

/-- The canonical projection `SubgroupCover X x₀ H → X`. -/
def proj (X : Type u) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : SubgroupCover X x₀ H → X :=
  Quotient.lift (fun p => p.1) (fun _ _ h => h.1)

@[simp]
theorem proj_mk (x : X) (γ : Path.Homotopic.Quotient x₀ x) :
    proj X x₀ H (mk x γ) = x := rfl

@[simp]
theorem proj_basepoint : proj X x₀ H (basepoint X x₀ H) = x₀ := rfl

theorem mk_eq_mk_iff {x y : X} {γ₁ : Path.Homotopic.Quotient x₀ x}
    {γ₂ : Path.Homotopic.Quotient x₀ y} :
    (mk x γ₁ : SubgroupCover X x₀ H) = mk y γ₂ ↔
      ∃ h : x = y, FundamentalGroup.fromPath (γ₁.trans (γ₂.cast rfl h).symm) ∈ H :=
  Quotient.eq (r := subgroupCoverSetoid X x₀ H)

theorem mk_eq_mk_same_iff {x : X} {γ₁ γ₂ : Path.Homotopic.Quotient x₀ x} :
    (mk x γ₁ : SubgroupCover X x₀ H) = mk x γ₂ ↔
      FundamentalGroup.fromPath (γ₁.trans γ₂.symm) ∈ H := by
  rw [mk_eq_mk_iff]
  simp [Path.Homotopic.Quotient.cast_rfl_rfl]

theorem mk_trans_eq_of_mk_eq {x y : X} {γ₁ γ₂ : Path.Homotopic.Quotient x₀ x}
    (h : (mk x γ₁ : SubgroupCover X x₀ H) = mk x γ₂) (δ : Path.Homotopic.Quotient x y) :
    (mk y (γ₁.trans δ) : SubgroupCover X x₀ H) = mk y (γ₂.trans δ) := by
  rw [mk_eq_mk_same_iff] at h ⊢
  have hsimp : (γ₁.trans δ).trans (γ₂.trans δ).symm = γ₁.trans γ₂.symm := by
    let p₁ : Quiver.Hom (FundamentalGroupoid.mk x₀) (FundamentalGroupoid.mk x) := γ₁
    let p₂ : Quiver.Hom (FundamentalGroupoid.mk x₀) (FundamentalGroupoid.mk x) := γ₂
    let d : Quiver.Hom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y) := δ
    change CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp p₁ d)
        (CategoryTheory.Groupoid.inv (CategoryTheory.CategoryStruct.comp p₂ d)) =
      CategoryTheory.CategoryStruct.comp p₁ (CategoryTheory.Groupoid.inv p₂)
    simp only [CategoryTheory.Groupoid.inv_eq_inv, CategoryTheory.IsIso.inv_comp,
      CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id_assoc]
  rw [hsimp]
  exact h

/-- The basic open sheet over `U` determined by a point `q : SubgroupCover X x₀ H`. -/
def basicOpen (U : Set X) (q : SubgroupCover X x₀ H) : Set (SubgroupCover X x₀ H) :=
  { q' | ∃ (x y : X) (γ : Path.Homotopic.Quotient x₀ x) (δ : Path x y),
      q = mk x γ ∧ Set.range δ ⊆ U ∧ q' = mk y (γ.trans (Path.Homotopic.Quotient.mk δ)) }

theorem mem_basicOpen_mk_iff {U : Set X} {x : X} {γ : Path.Homotopic.Quotient x₀ x}
    {q' : SubgroupCover X x₀ H} :
    q' ∈ basicOpen U (mk x γ : SubgroupCover X x₀ H) ↔
      ∃ (y : X) (δ : Path x y), Set.range δ ⊆ U ∧
        q' = mk y (γ.trans (Path.Homotopic.Quotient.mk δ)) := by
  constructor
  · rintro ⟨x', y, γ', δ, hq, hδ, rfl⟩
    obtain ⟨rfl, hmem⟩ := mk_eq_mk_iff.mp hq
    refine ⟨y, δ, hδ, ?_⟩
    exact (mk_trans_eq_of_mk_eq (mk_eq_mk_same_iff.mpr (by
      simpa [Path.Homotopic.Quotient.cast_rfl_rfl] using hmem))
      (Path.Homotopic.Quotient.mk δ)).symm
  · rintro ⟨y, δ, hδ, rfl⟩
    exact ⟨x, y, γ, δ, rfl, hδ, rfl⟩

theorem mem_basicOpen_self {U : Set X} {q : SubgroupCover X x₀ H}
    (hq : proj X x₀ H q ∈ U) : q ∈ basicOpen U q := by
  revert hq
  refine SubgroupCover.ind (motive := fun q => proj X x₀ H q ∈ U → q ∈ basicOpen U q)
    (fun x γ hq => ?_) q
  rw [mem_basicOpen_mk_iff]
  refine ⟨x, Path.refl x, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact hq
  · rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]

theorem proj_mem_of_mem_basicOpen {U : Set X} {q q' : SubgroupCover X x₀ H}
    (hq' : q' ∈ basicOpen U q) : proj X x₀ H q' ∈ U := by
  rcases hq' with ⟨_, y, _, δ, -, hδ, rfl⟩
  exact hδ ⟨1, δ.target⟩

theorem basicOpen_mono {U V : Set X} (hUV : U ⊆ V) (q : SubgroupCover X x₀ H) :
    basicOpen U q ⊆ basicOpen V q := by
  rintro q' ⟨x, y, γ, δ, hq, hδ, rfl⟩
  exact ⟨x, y, γ, δ, hq, hδ.trans hUV, rfl⟩

theorem basicOpen_eq_of_mem {U : Set X} {q q' : SubgroupCover X x₀ H}
    (hq' : q' ∈ basicOpen U q) : basicOpen U q' = basicOpen U q := by
  rcases hq' with ⟨x, y, γ, δ, rfl, hδ, rfl⟩
  ext q''
  rw [mem_basicOpen_mk_iff, mem_basicOpen_mk_iff]
  constructor
  · rintro ⟨z, η, hη, rfl⟩
    refine ⟨z, δ.trans η, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      rw [Path.trans_apply]
      split_ifs
      · exact hδ ⟨_, rfl⟩
      · exact hη ⟨_, rfl⟩
    · rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  · rintro ⟨z, η, hη, rfl⟩
    refine ⟨z, δ.symm.trans η, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      rw [Path.trans_apply]
      split_ifs
      · exact hδ ⟨_, rfl⟩
      · exact hη ⟨_, rfl⟩
    · rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk δ),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- The generating basis of open sets on `SubgroupCover X x₀ H`. -/
def basisSets (X : Type u) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : Set (Set (SubgroupCover X x₀ H)) :=
  { s | ∃ (U : Set X) (q : SubgroupCover X x₀ H),
      IsElementaryOpen U ∧ proj X x₀ H q ∈ U ∧ s = basicOpen U q }

instance instTopologicalSpace (X : Type u) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : TopologicalSpace (SubgroupCover X x₀ H) :=
  TopologicalSpace.generateFrom (basisSets X x₀ H)

theorem isOpen_basicOpen {U : Set X} {q : SubgroupCover X x₀ H}
    (hU : IsElementaryOpen U) (hq : proj X x₀ H q ∈ U) : IsOpen (basicOpen U q) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, q, hU, hq, rfl⟩

/-- When `X` is locally path-connected and semilocally simply connected, `basisSets` forms a
topological basis for `SubgroupCover X x₀ H`. -/
theorem isTopologicalBasis_basisSets
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    TopologicalSpace.IsTopologicalBasis (basisSets X x₀ H) where
  exists_subset_inter := by
    rintro _ ⟨U₁, q₁, hU₁, -, rfl⟩ _ ⟨U₂, q₂, hU₂, -, rfl⟩ q ⟨hq₁, hq₂⟩
    have hqU : proj X x₀ H q ∈ U₁ ∩ U₂ :=
      ⟨proj_mem_of_mem_basicOpen hq₁, proj_mem_of_mem_basicOpen hq₂⟩
    obtain ⟨W, ⟨hWopen, hqW, hWpc⟩, hWsub⟩ :=
      (isOpen_isPathConnected_basis (proj X x₀ H q)).mem_iff.mp
        ((hU₁.1.inter hU₂.1).mem_nhds hqU)
    have hWel : IsElementaryOpen W :=
      hU₁.mono_open_pathConnected (hWsub.trans Set.inter_subset_left) hWopen hWpc
    refine ⟨basicOpen W q, ⟨W, q, hWel, hqW, rfl⟩, mem_basicOpen_self hqW, ?_⟩
    rw [← basicOpen_eq_of_mem hq₁, ← basicOpen_eq_of_mem hq₂]
    exact Set.subset_inter (basicOpen_mono (hWsub.trans Set.inter_subset_left) q)
      (basicOpen_mono (hWsub.trans Set.inter_subset_right) q)
  sUnion_eq := by
    rw [Set.sUnion_eq_univ_iff]
    intro q
    obtain ⟨U, hUel, hqU, -⟩ := exists_isElementaryOpen_subset (x := proj X x₀ H q) Filter.univ_mem
    exact ⟨basicOpen U q, ⟨U, q, hUel, hqU, rfl⟩, mem_basicOpen_self hqU⟩
  eq_generateFrom := rfl

/-- The projection `SubgroupCover.proj` is continuous. -/
theorem continuous_proj [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    Continuous (proj X x₀ H) := by
  rw [continuous_def]
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  obtain ⟨U, hUel, hqU, hUW⟩ := exists_isElementaryOpen_subset (hW.mem_nhds hq)
  refine ⟨basicOpen U q, fun q' hq' => hUW (proj_mem_of_mem_basicOpen hq'),
    isOpen_basicOpen hUel hqU, mem_basicOpen_self hqU⟩

/-- On an elementary open set `U`, two points in `basicOpen U q` with the same projection
are equal. -/
theorem eq_of_mem_basicOpen_of_proj_eq {U : Set X} (hU : IsElementaryOpen U)
    {q q₁ q₂ : SubgroupCover X x₀ H}
    (h₁ : q₁ ∈ basicOpen U q) (h₂ : q₂ ∈ basicOpen U q)
    (hproj : proj X x₀ H q₁ = proj X x₀ H q₂) : q₁ = q₂ := by
  revert h₁ h₂
  refine SubgroupCover.ind
    (motive := fun q => q₁ ∈ basicOpen U q → q₂ ∈ basicOpen U q → q₁ = q₂)
    (fun x γ h₁ h₂ => ?_) q
  rw [mem_basicOpen_mk_iff] at h₁ h₂
  rcases h₁ with ⟨y₁, δ₁, hδ₁, rfl⟩
  rcases h₂ with ⟨y₂, δ₂, hδ₂, rfl⟩
  dsimp only [proj_mk] at hproj
  subst hproj
  have hhom : Path.Homotopic δ₁ δ₂ := hU.2.2 δ₁ δ₂ hδ₁ hδ₂
  rw [← Path.Homotopic.Quotient.eq] at hhom
  rw [hhom]

/-- On an elementary open set `U`, `proj` maps `basicOpen U q` bijectively onto `U`. -/
theorem exists_mem_basicOpen_proj_eq {U : Set X} (hU : IsElementaryOpen U)
    {q : SubgroupCover X x₀ H} (hq : proj X x₀ H q ∈ U) {y : X} (hy : y ∈ U) :
    ∃! q' : SubgroupCover X x₀ H, q' ∈ basicOpen U q ∧ proj X x₀ H q' = y := by
  revert hq
  refine SubgroupCover.ind
    (motive := fun q => proj X x₀ H q ∈ U →
      ∃! q' : SubgroupCover X x₀ H, q' ∈ basicOpen U q ∧ proj X x₀ H q' = y)
    (fun x γ hq => ?_) q
  have hxU : x ∈ U := hq
  obtain ⟨δ, hδ⟩ := hU.2.1.joinedIn x hxU y hy
  have hδr : Set.range δ ⊆ U := by rintro _ ⟨t, rfl⟩; exact hδ t
  refine ⟨mk y (γ.trans (Path.Homotopic.Quotient.mk δ)),
    ⟨mem_basicOpen_mk_iff.mpr ⟨y, δ, hδr, rfl⟩, rfl⟩, ?_⟩
  rintro q' ⟨hq', hpq'⟩
  exact eq_of_mem_basicOpen_of_proj_eq hU hq' (mem_basicOpen_mk_iff.mpr ⟨y, δ, hδr, rfl⟩) hpq'

/-- **The projection `SubgroupCover.proj` is a covering map** when `X` is locally path-connected
and semilocally simply connected. -/
theorem isCoveringMap_proj [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    IsCoveringMap (proj X x₀ H) := by
  intro x
  obtain ⟨U, hUel, hxU, -⟩ := exists_isElementaryOpen_subset (x := x) Filter.univ_mem
  have hdisc : DiscreteTopology (proj X x₀ H ⁻¹' {x}) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro e
    have he2 : proj X x₀ H e.1 = x := e.2
    have heq : ({e} : Set (proj X x₀ H ⁻¹' {x})) = Subtype.val ⁻¹' basicOpen U e.1 := by
      ext e'
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl
        exact mem_basicOpen_self (he2.symm ▸ hxU)
      · intro hmem
        have he'2 : proj X x₀ H e'.1 = x := e'.2
        exact Subtype.ext (eq_of_mem_basicOpen_of_proj_eq hUel hmem
          (mem_basicOpen_self (he2.symm ▸ hxU)) (he'2.trans he2.symm))
    rw [heq]
    exact (isOpen_basicOpen hUel (he2.symm ▸ hxU)).preimage continuous_subtype_val
  have hpre_open : IsOpen (proj X x₀ H ⁻¹' U) := hUel.1.preimage continuous_proj
  have hex_fiber : ∀ q : proj X x₀ H ⁻¹' U,
      ∃! e : proj X x₀ H ⁻¹' {x}, q.1 ∈ basicOpen U e.1 := by
    intro q
    obtain ⟨e₀, ⟨he₀mem, he₀proj⟩, huniq⟩ := exists_mem_basicOpen_proj_eq hUel q.2 hxU
    refine ⟨⟨e₀, he₀proj⟩, ?_, ?_⟩
    · show q.1 ∈ basicOpen U e₀
      rw [basicOpen_eq_of_mem he₀mem]
      exact mem_basicOpen_self q.2
    · intro e' he'
      have he'2 : proj X x₀ H e'.1 = x := e'.2
      have he₀' : e'.1 ∈ basicOpen U q.1 := by
        have hq' : basicOpen U q.1 = basicOpen U e'.1 := basicOpen_eq_of_mem he'
        rw [hq']
        exact mem_basicOpen_self (he'2.symm ▸ hxU)
      exact Subtype.ext (huniq e'.1 ⟨he₀', he'2⟩)
  let toFun (q : proj X x₀ H ⁻¹' U) : U × (proj X x₀ H ⁻¹' {x}) :=
    (⟨proj X x₀ H q.1, q.2⟩, (hex_fiber q).choose)
  let invFun (ye : U × (proj X x₀ H ⁻¹' {x})) : proj X x₀ H ⁻¹' U :=
    let h := exists_mem_basicOpen_proj_eq hUel ((ye.2.2 : proj X x₀ H ye.2.1 = x).symm ▸ hxU) ye.1.2
    ⟨h.choose, show proj X x₀ H h.choose ∈ U from h.choose_spec.1.2.symm ▸ ye.1.2⟩
  have hleft : ∀ q : proj X x₀ H ⁻¹' U, invFun (toFun q) = q := by
    intro q
    apply Subtype.ext
    dsimp only [invFun, toFun]
    set e := (hex_fiber q).choose
    have he2 : proj X x₀ H e.1 = x := e.2
    have hqe : q.1 ∈ basicOpen U e.1 := (hex_fiber q).choose_spec.1
    exact ((exists_mem_basicOpen_proj_eq hUel (he2.symm ▸ hxU) q.2).choose_spec.2 q.1
      ⟨hqe, rfl⟩).symm
  have hright : ∀ ye : U × (proj X x₀ H ⁻¹' {x}), toFun (invFun ye) = ye := by
    rintro ⟨y, e⟩
    have he2 : proj X x₀ H e.1 = x := e.2
    have hspec := (exists_mem_basicOpen_proj_eq hUel (he2.symm ▸ hxU) y.2).choose_spec.1
    refine Prod.ext (Subtype.ext hspec.2) ?_
    dsimp only [toFun, invFun]
    exact ((hex_fiber ⟨_, show proj X x₀ H _ ∈ U from hspec.2.symm ▸ y.2⟩).choose_spec.2
      e hspec.1).symm
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    intro q
    set e := (hex_fiber q).choose
    have he2 : proj X x₀ H e.1 = x := e.2
    have hqe : q.1 ∈ basicOpen U e.1 := (hex_fiber q).choose_spec.1
    have hnhds : Subtype.val ⁻¹' basicOpen U e.1 ∈ 𝓝 q :=
      ((isOpen_basicOpen hUel (he2.symm ▸ hxU)).preimage continuous_subtype_val).mem_nhds hqe
    refine ContinuousAt.congr
      (f := fun z : proj X x₀ H ⁻¹' U => (⟨proj X x₀ H z.1, z.2⟩, e))
      (((continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk
        continuous_const).continuousAt ?_
    filter_upwards [hnhds] with z hz
    refine Prod.ext rfl ?_
    exact (hex_fiber z).choose_spec.2 e hz
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y, e⟩
    have he2 : proj X x₀ H e.1 = x := e.2
    set q := invFun (y, e)
    have hq_spec := (exists_mem_basicOpen_proj_eq hUel (he2.symm ▸ hxU) y.2).choose_spec.1
    have hq_mem : q.1 ∈ basicOpen U e.1 := hq_spec.1
    have hq_proj : proj X x₀ H q.1 = y.1 := hq_spec.2
    rw [ContinuousAt, nhds_induced, Filter.tendsto_comap_iff]
    rw [(isTopologicalBasis_basisSets.nhds_hasBasis).tendsto_right_iff]
    rintro _ ⟨⟨W, q₀, hWel, -, rfl⟩, hqW⟩
    have hyW : y.1 ∈ U ∩ W := ⟨y.2, hq_proj ▸ proj_mem_of_mem_basicOpen hqW⟩
    obtain ⟨V, ⟨hVopen, hyV, hVpc⟩, hVsub⟩ :=
      (isOpen_isPathConnected_basis y.1).mem_iff.mp ((hUel.1.inter hWel.1).mem_nhds hyW)
    have hVel : IsElementaryOpen V :=
      hUel.mono_open_pathConnected (hVsub.trans Set.inter_subset_left) hVopen hVpc
    have hnhds : (Subtype.val ⁻¹' V) ×ˢ ({e} : Set (proj X x₀ H ⁻¹' {x})) ∈ 𝓝 (y, e) :=
      prod_mem_nhds ((hVopen.preimage continuous_subtype_val).mem_nhds hyV)
        ((isOpen_discrete _).mem_nhds rfl)
    refine Filter.mem_of_superset hnhds ?_
    rintro ⟨z, e'⟩ ⟨hzV, he'⟩
    change e' = e at he'
    rw [he']
    have hqV : proj X x₀ H q.1 ∈ V := hq_proj.symm ▸ hyV
    obtain ⟨q', ⟨hq'V, hq'proj⟩, -⟩ := exists_mem_basicOpen_proj_eq hVel hqV hzV
    have hq'_in_e : q' ∈ basicOpen U e.1 := by
      rw [← basicOpen_eq_of_mem hq_mem]
      exact basicOpen_mono (hVsub.trans Set.inter_subset_left) q.1 hq'V
    have hq'_eq : (invFun (z, e)).1 = q' :=
      ((exists_mem_basicOpen_proj_eq hUel (he2.symm ▸ hxU) z.2).choose_spec.2 q'
        ⟨hq'_in_e, hq'proj⟩).symm
    change (invFun (z, e)).1 ∈ basicOpen W q₀
    rw [hq'_eq, ← basicOpen_eq_of_mem hqW]
    exact basicOpen_mono (hVsub.trans Set.inter_subset_right) q.1 hq'V
  exact ⟨hdisc, U, hxU, hUel.1, hpre_open,
    ⟨{ toFun := toFun
       invFun := invFun
       left_inv := hleft
       right_inv := hright
       continuous_toFun := hcont_to
       continuous_invFun := hcont_inv }, fun _ => rfl⟩⟩

/-- `SubgroupCover X x₀ H` is locally path-connected whenever `X` is locally path-connected
and semilocally simply connected. -/
instance locallyPathConnectedSpace
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    LocallyPathConnectedSpace (SubgroupCover X x₀ H) := by
  refine LocallyPathConnectedSpace.of_bases
    (p := fun q s => s ∈ basisSets X x₀ H ∧ q ∈ s)
    (s := fun _ s => s)
    (fun q => isTopologicalBasis_basisSets.nhds_hasBasis) ?_
  rintro q _ ⟨⟨U, q₀, hUel, hq₀U, rfl⟩, hqmem⟩
  rw [← basicOpen_eq_of_mem hqmem]
  have hqU : proj X x₀ H q ∈ U := proj_mem_of_mem_basicOpen hqmem
  let f : U → SubgroupCover X x₀ H := fun y =>
    (exists_mem_basicOpen_proj_eq hUel hqU y.2).choose
  have hf_mem (y : U) : f y ∈ basicOpen U q :=
    (exists_mem_basicOpen_proj_eq hUel hqU y.2).choose_spec.1.1
  have hf_proj (y : U) : proj X x₀ H (f y) = y.1 :=
    (exists_mem_basicOpen_proj_eq hUel hqU y.2).choose_spec.1.2
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [ContinuousAt, (isTopologicalBasis_basisSets.nhds_hasBasis).tendsto_right_iff]
    rintro _ ⟨⟨W, q₁, hWel, -, rfl⟩, hfW⟩
    have hyW : y.1 ∈ U ∩ W := ⟨y.2, hf_proj y ▸ proj_mem_of_mem_basicOpen hfW⟩
    obtain ⟨V, ⟨hVopen, hyV, hVpc⟩, hVsub⟩ :=
      (isOpen_isPathConnected_basis y.1).mem_iff.mp ((hUel.1.inter hWel.1).mem_nhds hyW)
    have hVel : IsElementaryOpen V :=
      hUel.mono_open_pathConnected (hVsub.trans Set.inter_subset_left) hVopen hVpc
    refine Filter.mem_of_superset ((hVopen.preimage continuous_subtype_val).mem_nhds hyV) ?_
    intro z hzV
    obtain ⟨q', ⟨hq'V, hq'proj⟩, -⟩ :=
      exists_mem_basicOpen_proj_eq hVel (hf_proj y ▸ hyV) hzV
    have hq'U : q' ∈ basicOpen U q := by
      rw [← basicOpen_eq_of_mem (hf_mem y)]
      exact basicOpen_mono (hVsub.trans Set.inter_subset_left) (f y) hq'V
    have hq'eq : f z = q' :=
      ((exists_mem_basicOpen_proj_eq hUel hqU z.2).choose_spec.2 q' ⟨hq'U, hq'proj⟩).symm
    change f z ∈ basicOpen W q₁
    rw [hq'eq, ← basicOpen_eq_of_mem hfW]
    exact basicOpen_mono (hVsub.trans Set.inter_subset_right) (f y) hq'V
  have himg : f '' Set.univ = basicOpen U q := by
    ext q'
    constructor
    · rintro ⟨y, -, rfl⟩; exact hf_mem y
    · intro hq'
      refine ⟨⟨proj X x₀ H q', proj_mem_of_mem_basicOpen hq'⟩, trivial, ?_⟩
      exact ((exists_mem_basicOpen_proj_eq hUel hqU (proj_mem_of_mem_basicOpen hq')).choose_spec.2
        q' ⟨hq', rfl⟩).symm
  rw [← himg]
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hUel.2.1
  exact isPathConnected_univ.image hf_cont

/-- Explicit continuous path lift in `SubgroupCover X x₀ H` starting at `basepoint` and
ending at `mk x ⟦γ⟧`, built directly from Mathlib's `Path.subpath` and
`Path.Homotopy.subpathTransSubpath`. -/
def liftExplicit [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    {x : X} (γ : Path x₀ x) :
    Path (basepoint X x₀ H) (mk x (Path.Homotopic.Quotient.mk γ)) where
  toFun t := mk (γ t) (Path.Homotopic.Quotient.mk ((γ.subpath 0 t).cast γ.source.symm rfl))
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, (isTopologicalBasis_basisSets.nhds_hasBasis).tendsto_right_iff]
    rintro _ ⟨⟨U, q₀, hUel, -, rfl⟩, ht₀U⟩
    have hγt₀ : γ t₀ ∈ U := proj_mem_of_mem_basicOpen ht₀U
    have hopen : IsOpen (γ ⁻¹' U) := hUel.1.preimage γ.continuous
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen t₀ hγt₀
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hεpos) ?_
    intro t ht
    change mk (γ t) (Path.Homotopic.Quotient.mk ((γ.subpath 0 t).cast γ.source.symm rfl)) ∈
      basicOpen U q₀
    rw [← basicOpen_eq_of_mem ht₀U, mem_basicOpen_mk_iff]
    refine ⟨γ t, γ.subpath t₀ t, ?_, ?_⟩
    · rw [Path.range_subpath]
      rintro _ ⟨s, hs, rfl⟩
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht ⊢
      have hs' : (s : ℝ) ∈ Set.uIcc (t₀ : ℝ) (t : ℝ) := hs
      rw [Set.mem_uIcc] at hs'
      rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hdist : |(s : ℝ) - t₀| ≤ |(t : ℝ) - t₀| := by
          rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (le_trans h1 h2))]
          linarith
        exact lt_of_le_of_lt hdist ht
      · have hdist : |(s : ℝ) - t₀| ≤ |(t : ℝ) - t₀| := by
          rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (le_trans h1 h2))]
          linarith
        exact lt_of_le_of_lt hdist ht
    · have hsub : Path.Homotopic ((γ.subpath 0 t₀).trans (γ.subpath t₀ t)) (γ.subpath 0 t) :=
        ⟨Path.Homotopy.subpathTransSubpath γ 0 t₀ t⟩
      have hcast_hom : ∀ {y z w : X} (hy : x₀ = y) {p₁ : Path y z} {p₂ : Path z w} {q : Path y w},
          Path.Homotopic (p₁.trans p₂) q →
          Path.Homotopic ((p₁.cast hy rfl).trans p₂) (q.cast hy rfl) := by
        intro y z w hy p₁ p₂ q h
        subst hy
        exact h
      have hcast := hcast_hom γ.source.symm hsub
      rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans] at hcast
      rw [hcast]
  source' := by
    have h0 : (γ.subpath 0 0).cast γ.source.symm rfl = (Path.refl x₀).cast rfl γ.source := by
      ext s
      simp [Path.subpath, γ.source]
    change mk (γ 0) (Path.Homotopic.Quotient.mk ((γ.subpath 0 0).cast γ.source.symm rfl)) =
      mk x₀ (Path.Homotopic.Quotient.refl x₀)
    rw [h0, mk_eq_mk_iff]
    refine ⟨γ.source, ?_⟩
    rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_symm]
    exact H.one_mem
  target' := by
    have h1 : (γ.subpath 0 1).cast γ.source.symm rfl = γ.cast rfl γ.target := by
      ext s
      simp [Path.subpath]
    change mk (γ 1) (Path.Homotopic.Quotient.mk ((γ.subpath 0 1).cast γ.source.symm rfl)) =
      mk x (Path.Homotopic.Quotient.mk γ)
    rw [h1, mk_eq_mk_iff]
    refine ⟨γ.target, ?_⟩
    rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.trans_symm]
    exact H.one_mem

/-- `SubgroupCover X x₀ H` is path-connected whenever `X` is locally path-connected and
semilocally simply connected. -/
instance pathConnectedSpace [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    PathConnectedSpace (SubgroupCover X x₀ H) := by
  refine ⟨⟨basepoint X x₀ H⟩, fun q₁ q₂ => ?_⟩
  have hjoin : ∀ q : SubgroupCover X x₀ H, Joined (basepoint X x₀ H) q := by
    intro q
    refine SubgroupCover.ind (fun x γ => ?_) q
    refine Quotient.inductionOn γ fun δ => ?_
    exact ⟨liftExplicit δ⟩
  exact (hjoin q₁).symm.trans (hjoin q₂)

/-- The monodromy of `γ` acting on `basepoint` in `SubgroupCover X x₀ H` is `mk x γ`. -/
theorem monodromy_basepoint [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    {x : X} (γ : Path.Homotopic.Quotient x₀ x) :
    (isCoveringMap_proj (X := X) (x₀ := x₀) (H := H)).monodromy γ ⟨basepoint X x₀ H, rfl⟩ =
      ⟨mk x γ, rfl⟩ := by
  refine Quotient.inductionOn γ fun δ => ?_
  refine (isCoveringMap_proj (X := X) (x₀ := x₀) (H := H)).monodromy_eq_of_map_eq
    (Path.Homotopic.Quotient.mk (liftExplicit δ)) ?_
  have hmap : (liftExplicit δ).map (continuous_proj (X := X) (x₀ := x₀) (H := H)) = δ := by
    ext t
    rfl
  change (Path.Homotopic.Quotient.mk (liftExplicit δ)).map ⟨proj X x₀ H, continuous_proj⟩ =
    (Path.Homotopic.Quotient.mk δ).cast rfl rfl
  rw [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.cast_rfl_rfl, hmap]
  rfl

/-- The canonical projection `SubgroupCover X x₀ H → X` bundled as a `ContinuousMap`. -/
def projMap (X : Type u) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀))
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    C(SubgroupCover X x₀ H, X) :=
  ⟨proj X x₀ H, continuous_proj⟩

@[simp]
theorem projMap_basepoint [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    projMap X x₀ H (basepoint X x₀ H) = x₀ := rfl

/-- **Image fundamental group theorem** (Hatcher, Prop. 1.36; Munkres, Thm. 82.1): the image
of `π₁(SubgroupCover X x₀ H, basepoint)` under `proj_*` is exactly `H`. -/
theorem range_mapOfEq_proj [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    (FundamentalGroup.mapOfEq (projMap X x₀ H)
      (projMap_basepoint (X := X) (x₀ := x₀) (H := H))).range = H := by
  ext γ
  change γ ∈ (FundamentalGroup.mapOfEq ⟨proj X x₀ H, continuous_proj⟩
      (proj_basepoint (X := X) (x₀ := x₀) (H := H))).range ↔ γ ∈ H
  rw [mem_range_mapOfEq_iff_monodromy_eq (isCoveringMap_proj (X := X) (x₀ := x₀) (H := H))
    (proj_basepoint (X := X) (x₀ := x₀) (H := H)) γ, monodromy_basepoint]
  change (⟨mk x₀ γ.asHom, rfl⟩ : proj X x₀ H ⁻¹' {x₀}) = ⟨basepoint X x₀ H, rfl⟩ ↔ γ ∈ H
  rw [Subtype.ext_iff]
  change mk x₀ γ.asHom = mk x₀ (Path.Homotopic.Quotient.refl x₀) ↔ γ ∈ H
  rw [mk_eq_mk_same_iff]
  have hrefl : (Path.Homotopic.Quotient.refl x₀).symm = Path.Homotopic.Quotient.refl x₀ := by
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
  rw [hrefl, Path.Homotopic.Quotient.trans_refl]

end SubgroupCover

end SubgroupCoverDef

section UniversalCoverSection

universe u

/-- The **universal covering space** of `(X, x₀)`, defined as `SubgroupCover X x₀ ⊥`. -/
abbrev UniversalCover (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  SubgroupCover X x₀ ⊥

/-- **Existence of a simply connected universal cover** (Hatcher, §1.3, pp. 63–65):
For any locally path-connected, semilocally simply connected space `X`, `UniversalCover X x₀`
is simply connected. -/
instance UniversalCover.simplyConnectedSpace (X : Type u) [TopologicalSpace X] (x₀ : X)
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    SimplyConnectedSpace (UniversalCover X x₀) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun e γ => ?_⟩
  let cov := SubgroupCover.isCoveringMap_proj (X := X) (x₀ := x₀) (H := ⊥)
  let pC : C(UniversalCover X x₀, X) := SubgroupCover.projMap X x₀ ⊥
  have hp0 : pC (SubgroupCover.basepoint X x₀ ⊥) = x₀ :=
    SubgroupCover.projMap_basepoint (X := X) (x₀ := x₀) (H := ⊥)
  obtain ⟨Γ⟩ := PathConnectedSpace.joined (SubgroupCover.basepoint X x₀ ⊥) e
  let loop₀ : Path (SubgroupCover.basepoint X x₀ ⊥) (SubgroupCover.basepoint X x₀ ⊥) :=
    Γ.trans (γ.trans Γ.symm)
  have hmem : FundamentalGroup.mapOfEq pC hp0
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop₀)) ∈
      (⊥ : Subgroup (FundamentalGroup X x₀)) :=
    (SetLike.ext_iff.mp (SubgroupCover.range_mapOfEq_proj (X := X) (x₀ := x₀) (H := ⊥)) _).mp
      ⟨_, rfl⟩
  rw [Subgroup.mem_bot] at hmem
  have hinj : Injective (FundamentalGroup.mapOfEq pC hp0) := by
    intro a b hab
    have hab' : a.asHom.map pC = b.asHom.map pC := by
      have h := congrArg CategoryTheory.End.asHom hab
      simp only [FundamentalGroup.mapOfEq_apply] at h
      have h' := congrArg (fun q : Path.Homotopic.Quotient x₀ x₀ => q.cast hp0 hp0) h
      simpa [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] using h'
    exact CategoryTheory.End.ext (cov.injective_path_homotopic_map _ _ hab')
  have hloop₀_eq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop₀) = 1 :=
    hinj (hmem.trans (map_one _).symm)
  have hq : Path.Homotopic.Quotient.mk loop₀ =
      Path.Homotopic.Quotient.refl (SubgroupCover.basepoint X x₀ ⊥) :=
    congrArg CategoryTheory.End.asHom hloop₀_eq
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at hq
  have h1 := congrArg (fun p => (Path.Homotopic.Quotient.mk Γ).symm.trans
    (p.trans (Path.Homotopic.Quotient.mk Γ))) hq
  rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans] at h1
  have hfin : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.refl e := by
    calc Path.Homotopic.Quotient.mk γ
        = (Path.Homotopic.Quotient.refl e).trans
            ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.refl e)) := by
            rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
      _ = ((Path.Homotopic.Quotient.mk Γ).symm.trans (Path.Homotopic.Quotient.mk Γ)).trans
            ((Path.Homotopic.Quotient.mk γ).trans
              ((Path.Homotopic.Quotient.mk Γ).symm.trans (Path.Homotopic.Quotient.mk Γ))) := by
            rw [Path.Homotopic.Quotient.symm_trans]
      _ = (Path.Homotopic.Quotient.mk Γ).symm.trans
            (((Path.Homotopic.Quotient.mk Γ).trans
              ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk Γ).symm)).trans
              (Path.Homotopic.Quotient.mk Γ)) := by
            simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = Path.Homotopic.Quotient.refl e := h1
  rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq] at hfin
  exact hfin

end UniversalCoverSection

end

end TruthMines.Core.AlgebraicTopology.CoveringClassification
