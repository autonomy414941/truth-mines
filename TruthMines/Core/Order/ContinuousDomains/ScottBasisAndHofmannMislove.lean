/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Order.ContinuousDomains.WayBelowAndContinuous
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Sober
public import Mathlib.Topology.Specialization

import Mathlib.Order.Zorn

/-!
# Scott Topology Basis Theorem and the Hofmann–Mislove Theorem

This module formalizes the topological theory of continuous lattices and sober spaces following
Gierz–Hofmann–Keimel–Lawson–Mislove–Scott, *Continuous Lattices and Domains* (Cambridge University
Press, 2003), Chapter II, and Hofmann–Mislove (1981):

- `scottContinuous_iff_continuous` and `continuous_withScott_iff_scottContinuous`: exact
  identification of Scott-continuous maps and continuous maps for the Scott topology.
- `t0Space_withScott`: `WithScott L` is a `T₀`-space for every partial order `L`.
- **Scott Topology Basis Theorem** (Gierz et al., Theorem II-1.14):
  - `isOpen_scott_wayAbove`: for a continuous lattice `L`, every way-above set `↑↑x = wayAboveSet x`
    is open in `WithScott L`.
  - `isTopologicalBasis_wayAbove`: `{wayAboveSet x | x : L}` is a topological basis for
    `WithScott L`.
  - `locallyCompactSpace_withScott`: `WithScott L` is locally compact.
  - `quasiSober_withScott`: `WithScott L` is sober (`QuasiSober`).
- **Hofmann–Mislove Theorem** (Hofmann & Mislove 1981; Gierz et al., Theorem II-1.20):
  - `IsSaturated`, `CompactSaturated`, and `ScottOpenFilter`: saturated sets, compact saturated
    sets, and Scott-open filters of open sets.
  - `hofmannMislove_compact`, `hofmannMislove_saturated`, `hofmannMislove_filter_eq`,
    `hofmannMislove_inter_eq`, and `hofmannMisloveOrderIso`: for every `QuasiSober` space `X`,
    an order isomorphism `CompactSaturated X ≃o (ScottOpenFilter X)ᵒᵈ` via
    `K ↦ {U : Opens X | K ⊆ U}` and `ℱ ↦ ⋂ U ∈ ℱ, (U : Set X)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Order.ContinuousDomains

open Topology TopologicalSpace

section ScottContinuityBridge

/-- A map between preorders equipped with the Scott topology is Scott-continuous if and only if
it is topologically continuous. -/
theorem scottContinuous_iff_continuous {α β : Type*} [Preorder α] [Preorder β]
    [TopologicalSpace α] [TopologicalSpace β]
    [Topology.IsScott α Set.univ] [Topology.IsScott β Set.univ] {f : α → β} :
    ScottContinuous f ↔ Continuous f := by
  rw [← scottContinuousOn_univ]
  exact Topology.IsScott.scottContinuousOn_iff_continuous fun _ _ _ => Set.mem_univ _

/-- A map `f : L → M` between preorders is Scott-continuous if and only if the induced map
`WithScott L → WithScott M` is continuous. -/
theorem continuous_withScott_iff_scottContinuous {L M : Type*} [Preorder L] [Preorder M]
    {f : L → M} :
    Continuous (WithScott.toScott ∘ f ∘ WithScott.ofScott) ↔ ScottContinuous f :=
  scottContinuous_iff_continuous.symm

/-- For every partial order `L`, `WithScott L` is a `T₀`-space. -/
theorem t0Space_withScott {L : Type*} [PartialOrder L] : T0Space (WithScott L) := by
  refine ⟨fun a b hab => ?_⟩
  rw [inseparable_iff_closure_eq, Topology.IsScott.closure_singleton,
    Topology.IsScott.closure_singleton] at hab
  have h1 : WithScott.ofScott a ≤ WithScott.ofScott b := by
    have : a ∈ Set.Iic b := hab ▸ Set.mem_Iic.mpr le_rfl
    exact this
  have h2 : WithScott.ofScott b ≤ WithScott.ofScott a := by
    have : b ∈ Set.Iic a := hab.symm ▸ Set.mem_Iic.mpr le_rfl
    exact this
  exact WithScott.ofScott.injective (le_antisymm h1 h2)

end ScottContinuityBridge

section ScottTopologyBasis

variable {L : Type*} [CompleteLattice L]

/-- In a continuous lattice `L`, every way-above set `wayAboveSet x` is open in any topology
satisfying `Topology.IsScott L Set.univ`. -/
theorem isOpen_wayAbove [TopologicalSpace L] [Topology.IsScott L Set.univ]
    (hL : IsContinuousLattice L) (x : L) :
    IsOpen (wayAboveSet x) := by
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
  refine ⟨fun a b hab ha => ha.trans_le hab, ?_⟩
  intro D _ hne hdir a ha hxa
  have ha_eq : a = sSup D := ha.sSup_eq.symm
  rw [mem_wayAboveSet, ha_eq] at hxa
  obtain ⟨y, hxy, hyD⟩ := wayBelow_interpolation hL hxa
  obtain ⟨d, hd, hyd⟩ := hyD D hne hdir le_rfl
  exact ⟨d, hd, hxy.trans_le hyd⟩

/-- **Scott Topology Basis Theorem (Part 1)** (Gierz et al., Theorem II-1.14):
in a continuous lattice `L`, every way-above set `wayAboveSet x` is open in `WithScott L`. -/
theorem isOpen_scott_wayAbove (hL : IsContinuousLattice L) (x : L) :
    IsOpen (WithScott.ofScott ⁻¹' wayAboveSet x) := by
  let _ : TopologicalSpace L := Topology.scott L Set.univ
  have _ : Topology.IsScott L Set.univ := ⟨rfl⟩
  exact isOpen_wayAbove hL x

/-- Every Scott-open set containing `y` in a continuous lattice contains an element `x ≪ y`. -/
theorem exists_wayBelow_mem_of_isOpen_scott (hL : IsContinuousLattice L)
    {U : Set (WithScott L)} (hU : IsOpen U) {a : WithScott L} (ha : a ∈ U) :
    ∃ x : L, WayBelow x (WithScott.ofScott a) ∧ WithScott.toScott x ∈ U := by
  let _ : TopologicalSpace L := Topology.scott L Set.univ
  have _ : Topology.IsScott L Set.univ := ⟨rfl⟩
  let V : Set L := WithScott.toScott ⁻¹' U
  have hV : IsOpen V := hU
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)] at hV
  have hlub : IsLUB (wayBelowSet (WithScott.ofScott a)) (WithScott.ofScott a) := by
    have h0 := isLUB_sSup (wayBelowSet (WithScott.ofScott a))
    rwa [hL (WithScott.ofScott a)] at h0
  obtain ⟨x, hxwb, hxV⟩ :=
    hV.2 (Set.mem_univ _) (wayBelowSet_nonempty _) (directedOn_wayBelowSet _) hlub ha
  exact ⟨x, hxwb, hxV⟩

/-- **Scott Topology Basis Theorem (Part 2)** (Gierz et al., Theorem II-1.14):
the family of way-above sets `{wayAboveSet x | x : L}` forms a topological basis for
`WithScott L`. -/
theorem isTopologicalBasis_wayAbove (hL : IsContinuousLattice L) :
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun x : L => WithScott.ofScott ⁻¹' wayAboveSet x) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact isOpen_scott_wayAbove hL x
  · intro a U ha hU
    obtain ⟨x, hxa, hxU⟩ := exists_wayBelow_mem_of_isOpen_scott hL hU ha
    refine ⟨WithScott.ofScott ⁻¹' wayAboveSet x, ⟨x, rfl⟩, hxa, ?_⟩
    intro b hb
    have hupper : IsUpperSet U := Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hU
    exact hupper (show WithScott.toScott x ≤ b from hb.le) hxU

/-- Principal upper sets `Set.Ici x` are compact in `WithScott L`. -/
theorem isCompact_scott_Ici (x : L) : IsCompact (WithScott.ofScott ⁻¹' Set.Ici x) := by
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU hcov => ?_
  have hx : WithScott.toScott x ∈ ⋃ i, U i := hcov (show x ≤ x from le_rfl)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine ⟨{i}, ?_⟩
  intro a ha
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  have hupper : IsUpperSet (U i) := Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) (hU i)
  exact hupper (show WithScott.toScott x ≤ a from ha) hi

/-- Every continuous lattice with its Scott topology is locally compact
(Gierz et al., Theorem II-1.14). -/
theorem locallyCompactSpace_withScott (hL : IsContinuousLattice L) :
    LocallyCompactSpace (WithScott L) := by
  refine ⟨fun a U hU => ?_⟩
  obtain ⟨V, hVU, hVopen, haV⟩ := mem_nhds_iff.mp hU
  obtain ⟨x, hxa, hxV⟩ := exists_wayBelow_mem_of_isOpen_scott hL hVopen haV
  refine ⟨WithScott.ofScott ⁻¹' Set.Ici x, ?_, ?_, isCompact_scott_Ici x⟩
  · refine mem_nhds_iff.mpr ⟨WithScott.ofScott ⁻¹' wayAboveSet x, ?_,
      isOpen_scott_wayAbove hL x, hxa⟩
    intro b hb
    exact hb.le
  · intro b hb
    have hupper : IsUpperSet V := Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hVopen
    exact hVU (hupper (show WithScott.toScott x ≤ b from hb) hxV)

/-- **Scott Topology Basis Theorem (Part 3)** (Gierz et al., Proposition II-1.12 / Theorem II-1.14):
for every continuous lattice `L`, `WithScott L` is sober (`QuasiSober`). -/
theorem quasiSober_withScott (hL : IsContinuousLattice L) : QuasiSober (WithScott L) := by
  refine ⟨fun {S} hSirr hSclosed => ?_⟩
  let _ : TopologicalSpace L := Topology.scott L Set.univ
  have _ : Topology.IsScott L Set.univ := ⟨rfl⟩
  let S' : Set L := WithScott.toScott ⁻¹' S
  have hS'closed : IsClosed S' := hSclosed
  have hS'lower : IsLowerSet S' := Topology.IsScott.isLowerSet_of_isClosed hS'closed
  have hS'dir : DirSupClosed S' := Topology.IsScott.dirSupClosed_of_isClosed hS'closed
  let W : Set L := {w | ∃ x ∈ S', WayBelow w x}
  have hWne : W.Nonempty := by
    obtain ⟨a, ha⟩ := hSirr.nonempty
    exact ⟨⊥, WithScott.ofScott a, ha, bot_wayBelow _⟩
  have hWdir : DirectedOn (· ≤ ·) W := by
    rintro w₁ ⟨x₁, hx₁, hw₁⟩ w₂ ⟨x₂, hx₂, hw₂⟩
    have hU₁ : IsOpen (WithScott.ofScott ⁻¹' wayAboveSet w₁) := isOpen_scott_wayAbove hL w₁
    have hU₂ : IsOpen (WithScott.ofScott ⁻¹' wayAboveSet w₂) := isOpen_scott_wayAbove hL w₂
    have hne₁ : (S ∩ (WithScott.ofScott ⁻¹' wayAboveSet w₁)).Nonempty :=
      ⟨WithScott.toScott x₁, hx₁, hw₁⟩
    have hne₂ : (S ∩ (WithScott.ofScott ⁻¹' wayAboveSet w₂)).Nonempty :=
      ⟨WithScott.toScott x₂, hx₂, hw₂⟩
    obtain ⟨z, hzS, hzw₁, hzw₂⟩ := hSirr.isPreirreducible _ _ hU₁ hU₂ hne₁ hne₂
    refine ⟨w₁ ⊔ w₂, ⟨WithScott.ofScott z, hzS, wayBelow_sup_iff.mpr ⟨hzw₁, hzw₂⟩⟩,
      le_sup_left, le_sup_right⟩
  have hWsub : W ⊆ S' := by
    rintro w ⟨x, hx, hwx⟩
    exact hS'lower hwx.le hx
  have hsSup_eq : sSup W = sSup S' := by
    apply le_antisymm
    · exact sSup_le_sSup hWsub
    · refine sSup_le fun x hx => ?_
      rw [← hL x]
      exact sSup_le fun w hw => le_sSup ⟨x, hx, hw⟩
  have ha_mem : sSup S' ∈ S' := by
    have hlub : IsLUB W (sSup S') := by
      have h0 := isLUB_sSup W
      rwa [hsSup_eq] at h0
    exact hS'dir hWsub hWne hWdir hlub
  refine ⟨WithScott.toScott (sSup S'), ?_⟩
  rw [isGenericPoint_def, Topology.IsScott.closure_singleton]
  ext a
  constructor
  · intro ha
    exact hS'lower (show WithScott.ofScott a ≤ sSup S' from ha) ha_mem
  · intro ha
    exact le_sSup (show WithScott.ofScott a ∈ S' from ha)

end ScottTopologyBasis

section HofmannMislove

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A subset `K ⊆ X` of a topological space is *saturated* if it is upward-closed under the
specialization preorder (equivalently, an intersection of open subsets). -/
def IsSaturated (K : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ K → y ⤳ x → y ∈ K

/-- Saturation is equivalent to being an upper set in `Specialization X`. -/
theorem isSaturated_iff_isUpperSet_specialization {K : Set X} :
    IsSaturated K ↔ IsUpperSet (Specialization.ofEquiv ⁻¹' K) := by
  constructor
  · intro hK a b hab ha
    exact hK ha (Specialization.ofEquiv_specializes_ofEquiv.mpr hab)
  · intro hK x y hx hyx
    exact hK (a := Specialization.toEquiv x) (b := Specialization.toEquiv y)
      (Specialization.toEquiv_le_toEquiv.mpr hyx) hx

/-- A subset is saturated if and only if it equals the intersection of all open sets containing it
(Gierz et al., Proposition O-5.3). -/
theorem isSaturated_iff_sInter_isOpen {K : Set X} :
    IsSaturated K ↔ K = ⋂₀ {U : Set X | IsOpen U ∧ K ⊆ U} := by
  constructor
  · intro hK
    apply Set.Subset.antisymm
    · intro x hx
      refine Set.mem_sInter.mpr ?_
      rintro U ⟨_, hKU⟩
      exact hKU hx
    · intro y hy
      by_contra hyK
      have hUopen : IsOpen (closure ({y} : Set X))ᶜ := isClosed_closure.isOpen_compl
      have hKU : K ⊆ (closure ({y} : Set X))ᶜ := by
        intro x hx hxcl
        have hyx : y ⤳ x := specializes_iff_mem_closure.mpr hxcl
        exact hyK (hK hx hyx)
      have hyU : y ∈ (closure ({y} : Set X))ᶜ :=
        (Set.mem_sInter.mp hy) _ ⟨hUopen, hKU⟩
      exact hyU (subset_closure (Set.mem_singleton y))
  · intro hK x y hx hyx
    rw [hK]
    refine Set.mem_sInter.mpr ?_
    rintro U ⟨hUopen, hKU⟩
    exact hyx.mem_open hUopen (hKU hx)

/-- Every open set is saturated. -/
theorem isSaturated_of_isOpen {U : Set X} (hU : IsOpen U) : IsSaturated U :=
  fun _ _ hx hyx => hyx.mem_open hU hx

/-- An arbitrary intersection of saturated sets is saturated. -/
theorem isSaturated_biInter {ι : Type*} {s : Set ι} {f : ι → Set X}
    (h : ∀ i ∈ s, IsSaturated (f i)) : IsSaturated (⋂ i ∈ s, f i) := by
  intro x y hx hyx
  refine Set.mem_iInter₂.mpr fun i hi => h i hi (Set.mem_iInter₂.mp hx i hi) hyx

/-- For a saturated set `K`, the intersection of all `Opens X` containing `K` is `K`. -/
theorem hofmannMislove_inter_eq {K : Set X} (hK : IsSaturated K) :
    (⋂ U ∈ {U : Opens X | K ⊆ (U : Set X)}, (U : Set X)) = K := by
  apply Set.Subset.antisymm
  · intro y hy
    rw [isSaturated_iff_sInter_isOpen.mp hK]
    refine Set.mem_sInter.mpr ?_
    rintro U ⟨hUopen, hKU⟩
    exact Set.mem_iInter₂.mp hy ⟨U, hUopen⟩ hKU
  · intro x hx
    exact Set.mem_iInter₂.mpr fun _ hKU => hKU hx

/-- Compact saturated subsets of a topological space `X`, ordered by inclusion. -/
structure CompactSaturated (X : Type u) [TopologicalSpace X] where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Compactness of the subset. -/
  isCompact' : IsCompact carrier
  /-- Saturation of the subset. -/
  isSaturated' : IsSaturated carrier

namespace CompactSaturated

instance : SetLike (CompactSaturated X) X where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by
    cases K₁
    cases K₂
    congr

@[ext]
theorem ext {K₁ K₂ : CompactSaturated X} (h : (K₁ : Set X) = K₂) : K₁ = K₂ :=
  SetLike.coe_injective h

instance : PartialOrder (CompactSaturated X) :=
  PartialOrder.lift (fun K : CompactSaturated X => (K : Set X)) SetLike.coe_injective

theorem isCompact (K : CompactSaturated X) : IsCompact (K : Set X) := K.isCompact'

theorem isSaturated (K : CompactSaturated X) : IsSaturated (K : Set X) := K.isSaturated'

end CompactSaturated

/-- Scott-open filters on the lattice `Opens X` of open subsets of `X`
(Gierz et al., Definition II-1.19). Note that the improper filter `Set.univ` is included and
corresponds under the Hofmann–Mislove theorem to the empty compact saturated set `∅`. -/
structure ScottOpenFilter (X : Type u) [TopologicalSpace X] where
  /-- The underlying collection of open sets. -/
  carrier : Set (Opens X)
  /-- `⊤ = Set.univ` belongs to the filter. -/
  top_mem' : ⊤ ∈ carrier
  /-- Upward closure under inclusion of open sets. -/
  isUpperSet' : IsUpperSet carrier
  /-- Closure under binary intersections. -/
  inf_mem' : ∀ ⦃U V : Opens X⦄, U ∈ carrier → V ∈ carrier → U ⊓ V ∈ carrier
  /-- Inaccessibility by directed suprema (unions) of open sets. -/
  dirSupInacc' : DirSupInacc carrier

namespace ScottOpenFilter

instance : SetLike (ScottOpenFilter X) (Opens X) where
  coe ℱ := ℱ.carrier
  coe_injective ℱ₁ ℱ₂ h := by
    cases ℱ₁
    cases ℱ₂
    congr

@[ext]
theorem ext {ℱ₁ ℱ₂ : ScottOpenFilter X} (h : (ℱ₁ : Set (Opens X)) = ℱ₂) : ℱ₁ = ℱ₂ :=
  SetLike.coe_injective h

instance : PartialOrder (ScottOpenFilter X) :=
  PartialOrder.lift (fun ℱ : ScottOpenFilter X => (ℱ : Set (Opens X))) SetLike.coe_injective

theorem top_mem (ℱ : ScottOpenFilter X) : (⊤ : Opens X) ∈ ℱ := ℱ.top_mem'

theorem mem_of_le (ℱ : ScottOpenFilter X) {U V : Opens X} (hU : U ∈ ℱ) (hUV : U ≤ V) : V ∈ ℱ :=
  ℱ.isUpperSet' hUV hU

theorem inf_mem (ℱ : ScottOpenFilter X) {U V : Opens X} (hU : U ∈ ℱ) (hV : V ∈ ℱ) : U ⊓ V ∈ ℱ :=
  ℱ.inf_mem' hU hV

theorem dirSupInacc (ℱ : ScottOpenFilter X) : DirSupInacc (ℱ : Set (Opens X)) := ℱ.dirSupInacc'

/-- The intersection `⋂ U ∈ ℱ, (U : Set X)` associated to a Scott-open filter `ℱ`. -/
def inter (ℱ : ScottOpenFilter X) : Set X :=
  ⋂ U ∈ (ℱ : Set (Opens X)), (U : Set X)

@[simp]
theorem mem_inter {ℱ : ScottOpenFilter X} {x : X} :
    x ∈ ℱ.inter ↔ ∀ U ∈ ℱ, x ∈ (U : Set X) := by
  simp [inter]

end ScottOpenFilter

/-- Every compact saturated set `K` defines a Scott-open filter `{U : Opens X | K ⊆ U}` of its
open neighborhoods. -/
def CompactSaturated.openFilter (K : CompactSaturated X) : ScottOpenFilter X where
  carrier := {U : Opens X | (K : Set X) ⊆ (U : Set X)}
  top_mem' := fun _ _ => Set.mem_univ _
  isUpperSet' := fun _ _ hUV hKU => Set.Subset.trans hKU hUV
  inf_mem' := fun _ _ hKU hKV => Set.subset_inter hKU hKV
  dirSupInacc' := by
    intro D hne hdir W hW hKW
    have hW_eq : (W : Set X) = ⋃ U ∈ D, (U : Set X) := by
      rw [← hW.sSup_eq, Opens.coe_sSup]
    have hcov : (K : Set X) ⊆ ⋃ U : D, (U.1 : Set X) := by
      intro x hx
      have hxW : x ∈ (W : Set X) := hKW hx
      rw [hW_eq] at hxW
      obtain ⟨U, hUD, hxU⟩ := Set.mem_iUnion₂.mp hxW
      exact Set.mem_iUnion.mpr ⟨⟨U, hUD⟩, hxU⟩
    obtain ⟨F, hKF⟩ := K.isCompact.elim_finite_subcover
      (fun U : D => (U.1 : Set X)) (fun U => U.1.isOpen) hcov
    have hex : ∃ U₀ ∈ D, ∀ U ∈ F, U.1 ≤ U₀ := by
      clear hKF
      classical
      induction F using Finset.induction with
      | empty =>
        obtain ⟨U₀, hU₀⟩ := hne
        exact ⟨U₀, hU₀, by simp⟩
      | insert a s _ ih =>
        obtain ⟨U₁, hU₁D, hU₁⟩ := ih
        obtain ⟨U₀, hU₀D, haU₀, hU₁U₀⟩ := hdir a.1 a.2 U₁ hU₁D
        refine ⟨U₀, hU₀D, fun U hU => ?_⟩
        rcases Finset.mem_insert.mp hU with rfl | hUs
        · exact haU₀
        · exact (hU₁ U hUs).trans hU₁U₀
    obtain ⟨U₀, hU₀D, hFU₀⟩ := hex
    refine ⟨U₀, hU₀D, fun x hx => ?_⟩
    obtain ⟨U, hUF, hxU⟩ := Set.mem_iUnion₂.mp (hKF hx)
    exact hFU₀ U hUF hxU

/-- The intersection `ℱ.inter` of any Scott-open filter is saturated. -/
theorem hofmannMislove_saturated (ℱ : ScottOpenFilter X) : IsSaturated ℱ.inter :=
  isSaturated_biInter fun U _ => isSaturated_of_isOpen U.isOpen

/-- **Hofmann–Mislove Key Lemma** (Hofmann & Mislove 1981; Gierz et al., Theorem II-1.20):
in a `QuasiSober` space `X`, if a Scott-open filter `ℱ` satisfies `ℱ.inter ⊆ W` for an open set
`W : Opens X`, then `W ∈ ℱ`. -/
theorem hofmannMislove_mem_of_inter_subset [QuasiSober X] (ℱ : ScottOpenFilter X)
    {W : Opens X} (hW : ℱ.inter ⊆ (W : Set X)) : W ∈ ℱ := by
  by_contra hWnot
  let A : Set (Opens X) := {V : Opens X | W ≤ V ∧ V ∉ ℱ}
  have hchain : ∀ C ⊆ A, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ A, ∀ V ∈ C, V ≤ ub := by
    intro C hCA hCchain y hyC
    have hCne : C.Nonempty := ⟨y, hyC⟩
    refine ⟨sSup C, ⟨(hCA hyC).1.trans (le_sSup hyC), ?_⟩, fun V hV => le_sSup hV⟩
    intro hsup
    obtain ⟨V, hVC, hVℱ⟩ := ℱ.dirSupInacc hCne hCchain.directedOn (isLUB_sSup C) hsup
    exact (hCA hVC).2 hVℱ
  obtain ⟨M, hWM, hMmax⟩ := zorn_le_nonempty₀ A hchain W ⟨le_rfl, hWnot⟩
  have hMnot : M ∉ ℱ := hMmax.prop.2
  have hMlt : ∀ V : Opens X, M < V → V ∈ ℱ := by
    intro V hMV
    by_contra hVnot
    have hVA : V ∈ A := ⟨hWM.trans hMV.le, hVnot⟩
    exact hMV.not_ge (hMmax.le_of_ge hVA hMV.le)
  let Z : Set X := (M : Set X)ᶜ
  have hZclosed : IsClosed Z := M.isOpen.isClosed_compl
  have hZne : Z.Nonempty := by
    by_contra hZempty
    rw [Set.not_nonempty_iff_eq_empty] at hZempty
    have hMtop : M = ⊤ := Opens.ext (Set.compl_empty_iff.mp hZempty)
    exact hMnot (hMtop ▸ ℱ.top_mem)
  have hZirr : IsIrreducible Z := by
    refine ⟨hZne, fun U₁ U₂ hU₁ hU₂ hne₁ hne₂ => ?_⟩
    let O₁ : Opens X := ⟨U₁, hU₁⟩
    let O₂ : Opens X := ⟨U₂, hU₂⟩
    have hlt₁ : M < M ⊔ O₁ := by
      refine lt_of_le_of_ne le_sup_left fun heq => ?_
      obtain ⟨x, hxZ, hxU₁⟩ := hne₁
      have hxM : x ∈ (M : Set X) := by
        have hx : x ∈ ((M ⊔ O₁ : Opens X) : Set X) := Or.inr hxU₁
        rwa [← heq] at hx
      exact hxZ hxM
    have hlt₂ : M < M ⊔ O₂ := by
      refine lt_of_le_of_ne le_sup_left fun heq => ?_
      obtain ⟨x, hxZ, hxU₂⟩ := hne₂
      have hxM : x ∈ (M : Set X) := by
        have hx : x ∈ ((M ⊔ O₂ : Opens X) : Set X) := Or.inr hxU₂
        rwa [← heq] at hx
      exact hxZ hxM
    have hinf_mem : (M ⊔ O₁) ⊓ (M ⊔ O₂) ∈ ℱ := ℱ.inf_mem (hMlt _ hlt₁) (hMlt _ hlt₂)
    have hdist : (M ⊔ O₁) ⊓ (M ⊔ O₂) = M ⊔ (O₁ ⊓ O₂) := by
      ext x
      change (x ∈ (M : Set X) ∨ x ∈ U₁) ∧ (x ∈ (M : Set X) ∨ x ∈ U₂) ↔
        x ∈ (M : Set X) ∨ (x ∈ U₁ ∧ x ∈ U₂)
      exact or_and_left.symm
    rw [hdist] at hinf_mem
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub : (O₁ ⊓ O₂ : Opens X) ≤ M := by
      intro x hx
      by_contra hxM
      have : x ∈ Z ∩ (U₁ ∩ U₂) := ⟨hxM, hx⟩
      rw [hdisj] at this
      exact this
    have heq : M ⊔ (O₁ ⊓ O₂) = M := sup_eq_left.mpr hsub
    exact hMnot (heq ▸ hinf_mem)
  obtain ⟨x, hxgen⟩ := QuasiSober.sober hZirr hZclosed
  have hxK : x ∈ ℱ.inter := by
    rw [ScottOpenFilter.mem_inter]
    intro U hUℱ
    by_contra hxU
    have hZUc : Z ⊆ (U : Set X)ᶜ :=
      (hxgen.mem_closed_set_iff U.isOpen.isClosed_compl).mp hxU
    have hUM : U ≤ M := by
      intro y hyU
      by_contra hyM
      exact hZUc hyM hyU
    exact hMnot (ℱ.mem_of_le hUℱ hUM)
  have hxW : x ∈ (W : Set X) := hW hxK
  have hxM : x ∈ (M : Set X) := hWM hxW
  exact hxgen.mem hxM

/-- **Hofmann–Mislove Theorem (Filter Recovery)**: in a `QuasiSober` space `X`,
`{W : Opens X | ℱ.inter ⊆ W} = ℱ` for every Scott-open filter `ℱ`. -/
theorem hofmannMislove_filter_eq [QuasiSober X] (ℱ : ScottOpenFilter X) :
    {W : Opens X | ℱ.inter ⊆ (W : Set X)} = (ℱ : Set (Opens X)) := by
  ext W
  constructor
  · exact hofmannMislove_mem_of_inter_subset ℱ
  · intro hW x hx
    exact ScottOpenFilter.mem_inter.mp hx W hW

/-- **Hofmann–Mislove Theorem (Compactness)**: in a `QuasiSober` space `X`, the intersection
`ℱ.inter` of any Scott-open filter `ℱ` is compact. -/
theorem hofmannMislove_compact [QuasiSober X] (ℱ : ScottOpenFilter X) :
    IsCompact ℱ.inter := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU hcov => ?_
  let O : ι → Opens X := fun i => ⟨U i, hU i⟩
  let finOpen : Finset ι → Opens X := fun s => s.sup O
  let D : Set (Opens X) := Set.range finOpen
  have hDne : D.Nonempty := ⟨finOpen ∅, ∅, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
    exact ⟨finOpen (s₁ ∪ s₂), ⟨s₁ ∪ s₂, rfl⟩,
      Finset.sup_mono Finset.subset_union_left,
      Finset.sup_mono Finset.subset_union_right⟩
  have hDsup_cov : ℱ.inter ⊆ (sSup D : Opens X) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    have hle : finOpen {i} ≤ sSup D := le_sSup ⟨{i}, rfl⟩
    have hxi : x ∈ (finOpen {i} : Opens X) := by simpa [finOpen, O] using hi
    exact hle hxi
  have hDsup_mem : sSup D ∈ ℱ := hofmannMislove_mem_of_inter_subset ℱ hDsup_cov
  obtain ⟨_, ⟨s, rfl⟩, hsℱ⟩ := ℱ.dirSupInacc hDne hDdir (isLUB_sSup D) hDsup_mem
  refine ⟨s, fun x hx => ?_⟩
  have hxs : x ∈ ((finOpen s : Opens X) : Set X) :=
    ScottOpenFilter.mem_inter.mp hx (finOpen s) hsℱ
  have hcoe : ((finOpen s : Opens X) : Set X) = ⋃ i ∈ s, U i := by
    clear hsℱ hxs
    induction s using Finset.induction with
    | empty =>
      simp [finOpen]
    | insert a t _ ih =>
      simp only [finOpen, Finset.sup_insert, Opens.coe_sup, Finset.set_biUnion_insert]
      rw [← ih]
      rfl
  exact hcoe ▸ hxs

/-- Construct the compact saturated subset corresponding to a Scott-open filter in a `QuasiSober`
space. -/
def ScottOpenFilter.toCompactSaturated [QuasiSober X] (ℱ : ScottOpenFilter X) :
    CompactSaturated X where
  carrier := ℱ.inter
  isCompact' := hofmannMislove_compact ℱ
  isSaturated' := hofmannMislove_saturated ℱ

/-- **Hofmann–Mislove Theorem** (Hofmann & Mislove 1981; Gierz et al., Theorem II-1.20):
for every `QuasiSober` topological space `X`, the maps `K ↦ {U : Opens X | K ⊆ U}` and
`ℱ ↦ ⋂ U ∈ ℱ, U` form an order isomorphism between compact saturated subsets of `X` and the
order dual of Scott-open filters on `Opens X`. -/
def hofmannMisloveOrderIso (X : Type u) [TopologicalSpace X] [QuasiSober X] :
    CompactSaturated X ≃o (ScottOpenFilter X)ᵒᵈ where
  toFun K := OrderDual.toDual K.openFilter
  invFun ℱ := (OrderDual.ofDual ℱ).toCompactSaturated
  left_inv K := by
    apply CompactSaturated.ext
    change (K.openFilter).inter = (K : Set X)
    exact hofmannMislove_inter_eq K.isSaturated
  right_inv ℱ := by
    apply OrderDual.ofDual.injective
    apply ScottOpenFilter.ext
    change {W : Opens X | (OrderDual.ofDual ℱ).inter ⊆ (W : Set X)} =
      ((OrderDual.ofDual ℱ : ScottOpenFilter X) : Set (Opens X))
    exact hofmannMislove_filter_eq (OrderDual.ofDual ℱ)
  map_rel_iff' := by
    intro K₁ K₂
    change (K₂.openFilter : Set (Opens X)) ⊆ (K₁.openFilter : Set (Opens X)) ↔
      (K₁ : Set X) ⊆ (K₂ : Set X)
    constructor
    · intro h
      have h1 : (K₁ : Set X) = ⋂ U ∈ (K₁.openFilter : Set (Opens X)), (U : Set X) :=
        (hofmannMislove_inter_eq K₁.isSaturated).symm
      have h2 : (K₂ : Set X) = ⋂ U ∈ (K₂.openFilter : Set (Opens X)), (U : Set X) :=
        (hofmannMislove_inter_eq K₂.isSaturated).symm
      rw [h1, h2]
      exact Set.biInter_subset_biInter_left h
    · intro h U hU
      exact h.trans hU

end HofmannMislove

end TruthMines.Core.Order.ContinuousDomains
