/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.Antichain
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.PFilter
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Continuum
public import TruthMines.Core.SetTheory.PartitionCalculus.DeltaSystem

import Mathlib.Data.Finset.Card
import Mathlib.Logic.Encodable.Basic
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Forcing Posets, the Countable Chain Condition, and Martin's Axiom

This module develops the order-theoretic foundation of forcing posets and Martin's Axiom `MA(κ)`
following Kunen (*Set Theory: An Introduction to Independence Proofs*, Ch. II, §§2–3 & Ch. VII,
§5) and Jech (*Set Theory*, 3rd Millennium Ed., Ch. 14, Ch. 15, pp. 230–231, & Ch. 16), reusing
Mathlib's `Order.PFilter`, `Order.Ideal`, `Order.Cofinal`, `Order.idealOfCofinals`, `IsCoinitial`,
`IsCofinal`, `IsAntichain`, and `Set.countable_of_injective_of_countable_image`, together with
`delta_system_lemma_uncountable` from `TruthMines.Core.SetTheory.PartitionCalculus.DeltaSystem`.

We follow the standard forcing convention: in a preorder `(P, ≤)`, `q ≤ p` means that `q` is
stronger than (extends) `p`. A forcing filter is thus an `Order.PFilter P` (nonempty, downward
directed, upward closed), and dense subsets of `P` correspond directly to `IsCofinal` subsets
of `Pᵒᵈ`.

## Main Definitions and Results

- `Compatible`, `Incompatible`, `IsForcingAntichain`, `IsCCC`, `IsDense`, `IsGeneric`:
  standard forcing-poset notions built on `IsAntichain` and `Order.PFilter`.
- `rasiowa_sikorski_mem`, `rasiowa_sikorski`: the Rasiowa–Sikorski lemma for any preorder,
  obtained directly from Mathlib's `Order.idealOfCofinals` on `Pᵒᵈ`.
- `MartinAxiom κ`: Martin's Axiom at cardinal `κ`.
- `martinAxiom_aleph0`, `martinAxiom_mono`, `MartinAxiom.exists_generic_mem`,
  `MartinAxiom.exists_generic_preorder`, `MartinAxiom.downLift`: basic closure properties of
  `MA(κ)`, including pointed filters and preorder/universe transfers.
- `exists_ccc_subposet_card_le`, `martinAxiom_iff_card_le`: closure-subposet reduction showing
  that for infinite `κ`, `MA(κ)` is equivalent to its restriction to ccc posets of cardinality `≤ κ`.
- `FinPartialFun`, `not_martinAxiom_continuum`, `MartinAxiom.lt_continuum`: Cohen forcing on
  `ℕ ⇀ Bool` yields `¬ MartinAxiom (2 ^ ℵ₀)` and `MartinAxiom κ → κ < 2 ^ ℵ₀`.
- `IsLinked`, `IsCentered`, `IsSigmaLinked`, `IsSigmaCentered`, `IsKnaster`: strengthening
  criteria implying `IsCCC`, including preservation under binary and finite products.
- `FinSuppProd`, `isKnaster_finSuppProd`, `isCCC_finSuppProd`, `isKnaster_finPartialFun`,
  `isCCC_finPartialFun`: finite-support products of Knaster posets and finite partial-function
  forcing `Fn(I, J)` (for countable `J`) satisfy Knaster's property and hence the ccc, proved via
  `delta_system_lemma_uncountable`.
-/

@[expose] public section

set_option autoImplicit false

universe u v

open Cardinal Order Set
open TruthMines.Core.SetTheory.PartitionCalculus

namespace TruthMines.Core.SetTheory.MartinAxiom

/-! ### Compatibility, Forcing Antichains, CCC, and Dense Sets -/

section BasicForcing

variable {P : Type*} [Preorder P]

/-- Two conditions `p, q : P` are **compatible** if they have a common extension `r ≤ p, q`. -/
def Compatible (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

/-- Two conditions `p, q : P` are **incompatible** if they have no common extension. -/
def Incompatible (p q : P) : Prop :=
  ¬ Compatible p q

theorem Compatible.refl (p : P) : Compatible p p :=
  ⟨p, le_rfl, le_rfl⟩

theorem Compatible.symm {p q : P} (h : Compatible p q) : Compatible q p :=
  let ⟨r, hp, hq⟩ := h
  ⟨r, hq, hp⟩

theorem compatible_comm {p q : P} : Compatible p q ↔ Compatible q p :=
  ⟨Compatible.symm, Compatible.symm⟩

theorem Compatible.of_le {p q : P} (h : p ≤ q) : Compatible p q :=
  ⟨p, le_rfl, h⟩

theorem Compatible.of_ge {p q : P} (h : q ≤ p) : Compatible p q :=
  ⟨q, h, le_rfl⟩

theorem Compatible.mono_left {p p' q : P} (h : p ≤ p') (hc : Compatible p q) :
    Compatible p' q :=
  let ⟨r, hrp, hrq⟩ := hc
  ⟨r, hrp.trans h, hrq⟩

theorem Compatible.mono_right {p q q' : P} (h : q ≤ q') (hc : Compatible p q) :
    Compatible p q' :=
  let ⟨r, hrp, hrq⟩ := hc
  ⟨r, hrp, hrq.trans h⟩

theorem Incompatible.symm {p q : P} (h : Incompatible p q) : Incompatible q p :=
  fun hc => h hc.symm

theorem Incompatible.ne {p q : P} (h : Incompatible p q) : p ≠ q :=
  fun heq => h (heq ▸ Compatible.refl p)

theorem Incompatible.mono_left {p p' q : P} (h : p' ≤ p) (hi : Incompatible p q) :
    Incompatible p' q :=
  fun hc => hi (hc.mono_left h)

theorem Incompatible.mono_right {p q q' : P} (h : q' ≤ q) (hi : Incompatible p q) :
    Incompatible p q' :=
  fun hc => hi (hc.mono_right h)

/-- A **forcing antichain** in `P` is a set of pairwise incompatible conditions, expressed
directly via Mathlib's `IsAntichain`. -/
def IsForcingAntichain (A : Set P) : Prop :=
  IsAntichain (Compatible (P := P)) A

theorem isForcingAntichain_iff {A : Set P} :
    IsForcingAntichain A ↔ A.Pairwise Incompatible :=
  Iff.rfl

/-- A preorder `P` satisfies the **countable chain condition (ccc)** if every forcing antichain
in `P` is countable. -/
def IsCCC (P : Type*) [Preorder P] : Prop :=
  ∀ A : Set P, IsForcingAntichain A → A.Countable

theorem isCCC_iff_card_le_aleph0 :
    IsCCC P ↔ ∀ A : Set P, IsForcingAntichain A → #A ≤ ℵ₀ := by
  constructor
  · intro hP A hA
    exact Cardinal.le_aleph0_iff_set_countable.mpr (hP A hA)
  · intro hP A hA
    exact Cardinal.le_aleph0_iff_set_countable.mp (hP A hA)

theorem isCCC_of_countable [Countable P] : IsCCC P :=
  fun A _ => Set.to_countable A

/-- A subset `D ⊆ P` is **dense** in the forcing preorder `P` if every condition has an extension
in `D`; this is Mathlib's `IsCoinitial D`. -/
abbrev IsDense (D : Set P) : Prop :=
  IsCoinitial D

/-- Dense subsets of `P` are precisely cofinal subsets of the order dual `Pᵒᵈ`. -/
theorem isDense_iff_isCofinal_dual {D : Set P} :
    IsDense D ↔ IsCofinal (OrderDual.ofDual ⁻¹' D) := by
  constructor
  · intro hD x
    obtain ⟨q, hq, hle⟩ := hD (OrderDual.ofDual x)
    exact ⟨OrderDual.toDual q, hq, hle⟩
  · intro hD p
    obtain ⟨q, hq, hle⟩ := hD (OrderDual.toDual p)
    exact ⟨OrderDual.ofDual q, hq, hle⟩

/-- A filter `G : Order.PFilter P` is **`𝒟`-generic** if it intersects every set in `𝒟`. -/
def IsGeneric (G : Order.PFilter P) (𝒟 : Set (Set P)) : Prop :=
  ∀ D ∈ 𝒟, ((G : Set P) ∩ D).Nonempty

theorem IsGeneric.mono {G : Order.PFilter P} {𝒟₁ 𝒟₂ : Set (Set P)}
    (h : IsGeneric G 𝒟₂) (hsub : 𝒟₁ ⊆ 𝒟₂) : IsGeneric G 𝒟₁ :=
  fun D hD => h D (hsub hD)

/-- Downward-directedness of a forcing filter implies pairwise compatibility. -/
theorem compatible_of_mem_pfilter {G : Order.PFilter P} {p q : P}
    (hp : p ∈ G) (hq : q ∈ G) : Compatible p q := by
  obtain ⟨r, -, hrp, hrq⟩ := G.directed p hp q hq
  exact ⟨r, hrp, hrq⟩

/-- **Rasiowa–Sikorski Lemma (pointed)**: for any condition `p : P` and countable family `𝒟` of
dense subsets of `P`, there is a `𝒟`-generic filter `G : Order.PFilter P` with `p ∈ G`.
Derived directly from Mathlib's `Order.idealOfCofinals` on `Pᵒᵈ`. -/
theorem rasiowa_sikorski_mem (p : P) {𝒟 : Set (Set P)}
    (h𝒟_count : 𝒟.Countable) (h𝒟_dense : ∀ D ∈ 𝒟, IsDense D) :
    ∃ G : Order.PFilter P, p ∈ G ∧ IsGeneric G 𝒟 := by
  have : Countable 𝒟 := h𝒟_count.to_subtype
  let _ : Encodable 𝒟 := Encodable.ofCountable 𝒟
  let 𝒞 : 𝒟 → Order.Cofinal Pᵒᵈ := fun D =>
    ⟨OrderDual.ofDual ⁻¹' D.1, isDense_iff_isCofinal_dual.mp (h𝒟_dense D.1 D.2)⟩
  let G : Order.PFilter P := ⟨Order.idealOfCofinals (OrderDual.toDual p) 𝒞⟩
  refine ⟨G, Order.mem_idealOfCofinals (OrderDual.toDual p) 𝒞, ?_⟩
  intro D hD
  obtain ⟨x, hxD, hxI⟩ := Order.cofinal_meets_idealOfCofinals (OrderDual.toDual p) 𝒞 ⟨D, hD⟩
  exact ⟨OrderDual.ofDual x, hxI, hxD⟩

/-- **Rasiowa–Sikorski Lemma**: every nonempty preorder admits a filter meeting any countable
family of dense sets. -/
theorem rasiowa_sikorski [Nonempty P] {𝒟 : Set (Set P)}
    (h𝒟_count : 𝒟.Countable) (h𝒟_dense : ∀ D ∈ 𝒟, IsDense D) :
    ∃ G : Order.PFilter P, IsGeneric G 𝒟 := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨G, -, hG⟩ := rasiowa_sikorski_mem p h𝒟_count h𝒟_dense
  exact ⟨G, hG⟩

end BasicForcing

/-! ### Structural Preservation of CCC -/

section CCCTransfer

theorem isCCC_downset {P : Type*} [Preorder P] (hP : IsCCC P) (p : P) :
    IsCCC { q : P // q ≤ p } := by
  intro A hA
  have hval : IsForcingAntichain (Subtype.val '' A) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne ⟨r, hrx, hry⟩
    have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
    exact hA hx hy hxy ⟨⟨r, hrx.trans x.2⟩, hrx, hry⟩
  exact Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn (hP _ hval)

theorem isCCC_uLift_iff {P : Type u} [Preorder P] :
    IsCCC (ULift.{v} P) ↔ IsCCC P := by
  constructor
  · intro h A hA
    have hA' : IsForcingAntichain (ULift.up '' A) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne ⟨r, hrx, hry⟩
      exact hA hx hy (fun heq => hne (congrArg ULift.up heq)) ⟨r.down, hrx, hry⟩
    exact Set.countable_of_injective_of_countable_image ULift.up_injective.injOn (h _ hA')
  · intro h A hA
    have hA' : IsForcingAntichain (ULift.down '' A) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne ⟨r, hrx, hry⟩
      exact hA hx hy (fun heq => hne (congrArg ULift.down heq)) ⟨ULift.up r, hrx, hry⟩
    exact Set.countable_of_injective_of_countable_image ULift.down_injective.injOn (h _ hA')

theorem isCCC_antisymmetrization_iff {P : Type*} [Preorder P] :
    IsCCC (Antisymmetrization P LE.le) ↔ IsCCC P := by
  constructor
  · intro hQ A hA
    have hinj : Set.InjOn (toAntisymmetrization LE.le) A := by
      intro x hx y hy heq
      by_contra hne
      have hle : x ≤ y := toAntisymmetrization_le_toAntisymmetrization_iff.mp (le_of_eq heq)
      exact hA hx hy hne (Compatible.of_le hle)
    have himg : IsForcingAntichain (toAntisymmetrization LE.le '' A) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne ⟨r, hrx, hry⟩
      induction r using Quotient.inductionOn with
      | h r₀ =>
        have hxy : x ≠ y := fun h => hne (congrArg _ h)
        exact hA hx hy hxy ⟨r₀, hrx, hry⟩
    exact Set.countable_of_injective_of_countable_image hinj (hQ _ himg)
  · intro hP A hA
    choose f hf using fun x : A => Quotient.exists_rep x.1
    have hrange : IsForcingAntichain (Set.range f) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne ⟨r, hrx, hry⟩
      have hxy : x ≠ y := fun h => hne (congrArg f h)
      have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      refine hA x.2 y.2 hxy' ⟨toAntisymmetrization LE.le r, ?_, ?_⟩
      · rw [← hf x]; exact hrx
      · rw [← hf y]; exact hry
    have hfinj : Function.Injective f := by
      intro x y heq
      apply Subtype.ext
      rw [← hf x, ← hf y, heq]
    have hcount : (Set.range f).Countable := hP _ hrange
    have : Countable (Set.range f) := hcount.to_subtype
    have : Countable A := Function.Injective.countable
      (f := fun x : A => (⟨f x, ⟨x, rfl⟩⟩ : Set.range f))
      (fun x y h => hfinj (congrArg Subtype.val h))
    exact Set.countable_coe_iff.mp ‹Countable A›

end CCCTransfer

/-! ### Martin's Axiom -/

set_option linter.dupNamespace false in
/-- **Martin's Axiom at cardinal `κ`** (`MA(κ)`; Kunen Ch. II, Def. 2.5; Jech Ch. 16, Def. 16.11):
for every nonempty ccc partial order `P` and every family `𝒟` of at most `κ` dense subsets of `P`,
there exists a `𝒟`-generic filter in `P`. -/
def MartinAxiom (κ : Cardinal.{u}) : Prop :=
  ∀ {P : Type u} [PartialOrder P] [Nonempty P], IsCCC P →
    ∀ 𝒟 : Set (Set P), #𝒟 ≤ κ → (∀ D ∈ 𝒟, IsDense D) →
      ∃ G : Order.PFilter P, IsGeneric G 𝒟

/-- Monotonicity of `MA(κ)` (Kunen Ch. II, Lemma 2.6(a)). -/
theorem martinAxiom_mono {κ lam : Cardinal.{u}} (h : κ ≤ lam) (hMA : MartinAxiom lam) :
    MartinAxiom κ :=
  fun hCCC 𝒟 h𝒟 hdense => hMA hCCC 𝒟 (h𝒟.trans h) hdense

/-- `MA(ℵ₀)` holds unconditionally in ZFC by the Rasiowa–Sikorski lemma
(Kunen Ch. II, Lemma 2.6(c); Jech Ch. 14, Lemma 14.4). -/
theorem martinAxiom_aleph0 : MartinAxiom.{u} ℵ₀ := by
  intro P _ _ _ 𝒟 h𝒟 hdense
  exact rasiowa_sikorski (Cardinal.le_aleph0_iff_set_countable.mp h𝒟) hdense

theorem martinAxiom_of_le_aleph0 {κ : Cardinal.{u}} (h : κ ≤ ℵ₀) : MartinAxiom κ :=
  martinAxiom_mono h martinAxiom_aleph0

set_option linter.dupNamespace false in
/-- Pointed form of `MA(κ)`: given any condition `p : P` in a ccc partial order, there is a
`𝒟`-generic filter containing `p`. -/
theorem MartinAxiom.exists_generic_mem {κ : Cardinal.{u}} (hMA : MartinAxiom κ)
    {P : Type u} [PartialOrder P] (hCCC : IsCCC P) (p : P)
    (𝒟 : Set (Set P)) (h𝒟 : #𝒟 ≤ κ) (hdense : ∀ D ∈ 𝒟, IsDense D) :
    ∃ G : Order.PFilter P, p ∈ G ∧ IsGeneric G 𝒟 := by
  let Q := { q : P // q ≤ p }
  have : Nonempty Q := ⟨⟨p, le_rfl⟩⟩
  have hQCCC : IsCCC Q := isCCC_downset hCCC p
  let pull : Set P → Set Q := fun D => Subtype.val ⁻¹' D
  let 𝒟' : Set (Set Q) := pull '' 𝒟
  have h𝒟'_card : #𝒟' ≤ κ := (Cardinal.mk_image_le (f := pull)).trans h𝒟
  have h𝒟'_dense : ∀ E ∈ 𝒟', IsDense E := by
    rintro _ ⟨D, hD, rfl⟩ ⟨q, hqp⟩
    obtain ⟨r, hrD, hrq⟩ := hdense D hD q
    exact ⟨⟨r, hrq.trans hqp⟩, hrD, hrq⟩
  obtain ⟨G₀, hG₀⟩ := hMA hQCCC 𝒟' h𝒟'_card h𝒟'_dense
  let S : Set P := { x : P | ∃ q ∈ G₀, q.1 ≤ x }
  have hS_pfilter : Order.IsPFilter S := by
    refine Order.IsPFilter.of_def ?_ ?_ ?_
    · obtain ⟨q, hq⟩ := G₀.nonempty
      exact ⟨q.1, q, hq, le_rfl⟩
    · rintro x ⟨qx, hqx, hqx_le⟩ y ⟨qy, hqy, hqy_le⟩
      obtain ⟨r, hrG, hrqx, hrqy⟩ := G₀.directed qx hqx qy hqy
      exact ⟨r.1, ⟨r, hrG, le_rfl⟩, show r.1 ≤ x from le_trans hrqx hqx_le,
        show r.1 ≤ y from le_trans hrqy hqy_le⟩
    · rintro x y hxy ⟨q, hq, hqx⟩
      exact ⟨q, hq, hqx.trans hxy⟩
  refine ⟨hS_pfilter.toPFilter, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := G₀.nonempty
    exact ⟨q, hq, q.2⟩
  · intro D hD
    obtain ⟨q, hqG, hqD⟩ := hG₀ (pull D) ⟨D, hD, rfl⟩
    exact ⟨q.1, ⟨q, hqG, le_rfl⟩, hqD⟩

set_option linter.dupNamespace false in
/-- Preorder form of `MA(κ)` (pointed): `MA(κ)` extends from partial orders to arbitrary ccc
preorders via `Antisymmetrization`. -/
theorem MartinAxiom.exists_generic_preorder_mem {κ : Cardinal.{u}} (hMA : MartinAxiom κ)
    {P : Type u} [Preorder P] (hCCC : IsCCC P) (p : P)
    (𝒟 : Set (Set P)) (h𝒟 : #𝒟 ≤ κ) (hdense : ∀ D ∈ 𝒟, IsDense D) :
    ∃ G : Order.PFilter P, p ∈ G ∧ IsGeneric G 𝒟 := by
  let Q := Antisymmetrization P LE.le
  let π : P → Q := toAntisymmetrization LE.le
  have hQCCC : IsCCC Q := isCCC_antisymmetrization_iff.mpr hCCC
  let 𝒟' : Set (Set Q) := (fun D => π '' D) '' 𝒟
  have h𝒟'_card : #𝒟' ≤ κ := (Cardinal.mk_image_le).trans h𝒟
  have h𝒟'_dense : ∀ E ∈ 𝒟', IsDense E := by
    rintro _ ⟨D, hD, rfl⟩ x
    induction x using Quotient.inductionOn with
    | h x₀ =>
      obtain ⟨q, hqD, hqx⟩ := hdense D hD x₀
      exact ⟨π q, ⟨q, hqD, rfl⟩, hqx⟩
  obtain ⟨G₀, hpG₀, hG₀⟩ := hMA.exists_generic_mem hQCCC (π p) 𝒟' h𝒟'_card h𝒟'_dense
  let S : Set P := π ⁻¹' (G₀ : Set Q)
  have hS_pfilter : Order.IsPFilter S := by
    refine Order.IsPFilter.of_def ⟨p, hpG₀⟩ ?_ ?_
    · intro x hx y hy
      obtain ⟨z, hzG, hzx, hzy⟩ := G₀.directed (π x) hx (π y) hy
      induction z using Quotient.inductionOn with
      | h z₀ =>
        exact ⟨z₀, hzG, hzx, hzy⟩
    · intro x y hxy hx
      exact G₀.mem_of_le (show π x ≤ π y from hxy) hx
  refine ⟨hS_pfilter.toPFilter, hpG₀, ?_⟩
  intro D hD
  obtain ⟨z, hzG, q, hqD, rfl⟩ := hG₀ (π '' D) ⟨D, hD, rfl⟩
  exact ⟨q, hzG, hqD⟩

set_option linter.dupNamespace false in
theorem MartinAxiom.exists_generic_preorder {κ : Cardinal.{u}} (hMA : MartinAxiom κ)
    {P : Type u} [Preorder P] [Nonempty P] (hCCC : IsCCC P)
    (𝒟 : Set (Set P)) (h𝒟 : #𝒟 ≤ κ) (hdense : ∀ D ∈ 𝒟, IsDense D) :
    ∃ G : Order.PFilter P, IsGeneric G 𝒟 := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨G, -, hG⟩ := hMA.exists_generic_preorder_mem hCCC p 𝒟 h𝒟 hdense
  exact ⟨G, hG⟩

set_option linter.dupNamespace false in
/-- Indexed-family form of `MA(κ)` (pointed, for arbitrary preorders). -/
theorem MartinAxiom.exists_generic_indexed_mem {κ : Cardinal.{u}} (hMA : MartinAxiom κ)
    {P : Type u} [Preorder P] (hCCC : IsCCC P) (p : P)
    {ι : Type u} (hι : #ι ≤ κ) (𝒟 : ι → Set P) (hdense : ∀ i, IsDense (𝒟 i)) :
    ∃ G : Order.PFilter P, p ∈ G ∧ ∀ i, ((G : Set P) ∩ 𝒟 i).Nonempty := by
  have hrange : #(Set.range 𝒟) ≤ κ := Cardinal.mk_range_le.trans hι
  have hrange_dense : ∀ D ∈ Set.range 𝒟, IsDense D := by
    rintro _ ⟨i, rfl⟩
    exact hdense i
  obtain ⟨G, hpG, hG⟩ := hMA.exists_generic_preorder_mem hCCC p (Set.range 𝒟) hrange hrange_dense
  exact ⟨G, hpG, fun i => hG (𝒟 i) ⟨i, rfl⟩⟩

set_option linter.dupNamespace false in
/-- Universe downward transfer: `MA(lift κ)` at universe `u` implies `MA(κ)` at universe `0`. -/
theorem MartinAxiom.downLift {κ : Cardinal.{0}}
    (hMA : MartinAxiom.{u} (Cardinal.lift.{u} κ)) : MartinAxiom.{0} κ := by
  intro P _ _ hCCC 𝒟 h𝒟 hdense
  have hCCC' : IsCCC (ULift.{u} P) := isCCC_uLift_iff.mpr hCCC
  let liftSet : Set P → Set (ULift.{u} P) := fun D => ULift.down ⁻¹' D
  let 𝒟' : Set (Set (ULift.{u} P)) := liftSet '' 𝒟
  have h𝒟'_card : #𝒟' ≤ Cardinal.lift.{u} κ := by
    calc #𝒟' ≤ #(ULift.{u} 𝒟) := by
          have hsurj : Function.Surjective
              (fun x : ULift.{u} 𝒟 => (⟨liftSet x.down.1, ⟨x.down.1, x.down.2, rfl⟩⟩ : 𝒟')) := by
            rintro ⟨_, D, hD, rfl⟩
            exact ⟨ULift.up ⟨D, hD⟩, rfl⟩
          exact Cardinal.mk_le_of_surjective hsurj
      _ = Cardinal.lift.{u} #𝒟 := Cardinal.mk_uLift 𝒟
      _ ≤ Cardinal.lift.{u} κ := Cardinal.lift_le.mpr h𝒟
  have h𝒟'_dense : ∀ E ∈ 𝒟', IsDense E := by
    rintro _ ⟨D, hD, rfl⟩ ⟨p⟩
    obtain ⟨q, hqD, hqp⟩ := hdense D hD p
    exact ⟨ULift.up q, hqD, hqp⟩
  obtain ⟨G', hG'⟩ := hMA hCCC' 𝒟' h𝒟'_card h𝒟'_dense
  let S : Set P := ULift.up ⁻¹' (G' : Set (ULift.{u} P))
  have hS_pfilter : Order.IsPFilter S := by
    refine Order.IsPFilter.of_def ?_ ?_ ?_
    · obtain ⟨⟨p⟩, hp⟩ := G'.nonempty
      exact ⟨p, hp⟩
    · intro x hx y hy
      obtain ⟨⟨r⟩, hrG, hrx, hry⟩ := G'.directed (ULift.up x) hx (ULift.up y) hy
      exact ⟨r, hrG, hrx, hry⟩
    · intro x y hxy hx
      exact G'.mem_of_le (show ULift.up x ≤ ULift.up y from hxy) hx
  refine ⟨hS_pfilter.toPFilter, ?_⟩
  intro D hD
  obtain ⟨⟨q⟩, hqG, hqD⟩ := hG' (liftSet D) ⟨D, hD, rfl⟩
  exact ⟨q, hqG, hqD⟩

/-! ### Closure Subposet Reduction (`#Q ≤ κ`) -/

/-- **Closure subposet lemma** (Kunen Ch. II, Lemma 3.1): given a nonempty ccc
partial order `P`, an infinite cardinal `κ`, and a family `𝒟` of at most `κ` dense subsets of `P`,
there is a nonempty subposet `Q ⊆ P` with `#Q ≤ κ` such that compatibility in `Q` agrees with
compatibility in `P` (hence `Q` is ccc) and every `D ∈ 𝒟` restricts to a dense subset of `Q`. -/
theorem exists_ccc_subposet_card_le {P : Type u} [PartialOrder P] [Nonempty P]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hCCC : IsCCC P)
    (𝒟 : Set (Set P)) (h𝒟 : #𝒟 ≤ κ) (hdense : ∀ D ∈ 𝒟, IsDense D) :
    ∃ Q : Set P, Q.Nonempty ∧ #Q ≤ κ ∧
      (∀ x : Q, ∀ y : Q, Compatible x y ↔ Compatible x.1 y.1) ∧
      IsCCC Q ∧
      (∀ D ∈ 𝒟, IsDense ((Subtype.val : Q → P) ⁻¹' D)) := by
  classical
  let p₀ : P := Classical.arbitrary P
  let stepDense : P → 𝒟 → P := fun q D =>
    (hdense D.1 D.2 q).choose
  have hstepDense_mem : ∀ q D, stepDense q D ∈ D.1 := fun q D =>
    (hdense D.1 D.2 q).choose_spec.1
  have hstepDense_le : ∀ q D, stepDense q D ≤ q := fun q D =>
    (hdense D.1 D.2 q).choose_spec.2
  let stepCompat : P → P → P := fun x y =>
    if h : Compatible x y then h.choose else x
  have hstepCompat_le : ∀ {x y : P}, Compatible x y →
      stepCompat x y ≤ x ∧ stepCompat x y ≤ y := by
    intro x y h
    simp only [stepCompat, dite_eq_left, h]
    exact h.choose_spec
  let step : Set P → Set P := fun S =>
    S ∪ (Set.range (fun a : S × 𝒟 => stepDense a.1.1 a.2)) ∪
      (Set.range (fun a : S × S => stepCompat a.1.1 a.2.1))
  let seq : ℕ → Set P := fun n => Nat.rec {p₀} (fun _ S => step S) n
  have hseq_mono : ∀ n, seq n ⊆ seq (n + 1) := by
    intro n x hx
    exact Or.inl (Or.inl hx)
  have hseq_le : ∀ {m n}, m ≤ n → seq m ⊆ seq n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hseq_mono _)
  have hseq_card : ∀ n, #↥(seq n) ≤ κ := by
    intro n
    induction n with
    | zero =>
      simpa [seq] using (Cardinal.one_le_aleph0.trans hκ)
    | succ n ih =>
      have h1 : #(Set.range (fun a : ↥(seq n) × ↥𝒟 => stepDense a.1.1 a.2)) ≤ κ := by
        calc _ ≤ #(↥(seq n) × ↥𝒟) := Cardinal.mk_range_le
          _ = #↥(seq n) * #𝒟 := by simp [Cardinal.mk_prod]
          _ ≤ κ * κ := by gcongr
          _ = κ := Cardinal.mul_eq_self hκ
      have h2 : #(Set.range (fun a : ↥(seq n) × ↥(seq n) => stepCompat a.1.1 a.2.1)) ≤ κ := by
        calc _ ≤ #(↥(seq n) × ↥(seq n)) := Cardinal.mk_range_le
          _ = #↥(seq n) * #↥(seq n) := by simp [Cardinal.mk_prod]
          _ ≤ κ * κ := by gcongr
          _ = κ := Cardinal.mul_eq_self hκ
      have hsum1 : #↥(seq n ∪ Set.range (fun a : ↥(seq n) × ↥𝒟 => stepDense a.1.1 a.2)) ≤ κ := by
        calc _ ≤ #↥(seq n) + #(Set.range (fun a : ↥(seq n) × ↥𝒟 => stepDense a.1.1 a.2)) :=
              Cardinal.mk_union_le _ _
          _ ≤ κ + κ := add_le_add ih h1
          _ = κ := Cardinal.add_eq_self hκ
      calc #↥(seq (n + 1))
          ≤ #↥(seq n ∪ Set.range (fun a : ↥(seq n) × ↥𝒟 => stepDense a.1.1 a.2)) +
            #(Set.range (fun a : ↥(seq n) × ↥(seq n) => stepCompat a.1.1 a.2.1)) :=
              Cardinal.mk_union_le _ _
        _ ≤ κ + κ := add_le_add hsum1 h2
        _ = κ := Cardinal.add_eq_self hκ
  let Q : Set P := ⋃ n, seq n
  have hQ_nonempty : Q.Nonempty := ⟨p₀, Set.mem_iUnion.mpr ⟨0, Set.mem_singleton p₀⟩⟩
  have hQ_card : #Q ≤ κ := by
    have hQ_eq : Q = ⋃ n : ULift.{u} ℕ, seq n.down := by
      ext x
      simp [Q]
    rw [hQ_eq]
    calc #↥(⋃ n : ULift.{u} ℕ, seq n.down)
        ≤ #(ULift.{u} ℕ) * ⨆ n : ULift.{u} ℕ, #↥(seq n.down) := Cardinal.mk_iUnion_le _
      _ ≤ ℵ₀ * κ := by
          have hsup : (⨆ n : ULift.{u} ℕ, #↥(seq n.down)) ≤ κ :=
            ciSup_le (fun n => hseq_card n.down)
          rw [Cardinal.mk_uLift, Cardinal.mk_denumerable, Cardinal.lift_aleph0]
          gcongr
      _ = κ := Cardinal.mul_eq_right hκ hκ Cardinal.aleph0_ne_zero
  have hQ_compat : ∀ x : Q, ∀ y : Q, Compatible x y ↔ Compatible x.1 y.1 := by
    intro x y
    constructor
    · rintro ⟨r, hrx, hry⟩
      exact ⟨r.1, hrx, hry⟩
    · intro hxy
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp x.2
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp y.2
      let k := max m n
      have hxk : x.1 ∈ seq k := hseq_le (le_max_left m n) hm
      have hyk : y.1 ∈ seq k := hseq_le (le_max_right m n) hn
      have hr_mem : stepCompat x.1 y.1 ∈ Q := by
        refine Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩
        exact ⟨(⟨x.1, hxk⟩, ⟨y.1, hyk⟩), rfl⟩
      exact ⟨⟨stepCompat x.1 y.1, hr_mem⟩, (hstepCompat_le hxy).1, (hstepCompat_le hxy).2⟩
  have hQ_ccc : IsCCC Q := by
    intro A hA
    have hval : IsForcingAntichain (Subtype.val '' A) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hc
      exact hA hx hy (fun h => hne (congrArg Subtype.val h)) ((hQ_compat x y).mpr hc)
    exact Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn (hCCC _ hval)
  have hQ_dense : ∀ D ∈ 𝒟, IsDense ((Subtype.val : Q → P) ⁻¹' D) := by
    intro D hD x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.2
    have hr_mem : stepDense x.1 ⟨D, hD⟩ ∈ Q := by
      refine Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ?_)⟩
      exact ⟨(⟨x.1, hn⟩, ⟨D, hD⟩), rfl⟩
    exact ⟨⟨stepDense x.1 ⟨D, hD⟩, hr_mem⟩, hstepDense_mem x.1 ⟨D, hD⟩, hstepDense_le x.1 ⟨D, hD⟩⟩
  exact ⟨Q, hQ_nonempty, hQ_card, hQ_compat, hQ_ccc, hQ_dense⟩

/-- For any infinite cardinal `κ`, `MA(κ)` is equivalent to its restriction to nonempty ccc partial
orders of cardinality at most `κ` (Kunen Ch. II, Lemma 3.1). -/
theorem martinAxiom_iff_card_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    MartinAxiom κ ↔
      ∀ {P : Type u} [PartialOrder P] [Nonempty P], #P ≤ κ → IsCCC P →
        ∀ 𝒟 : Set (Set P), #𝒟 ≤ κ → (∀ D ∈ 𝒟, IsDense D) →
          ∃ G : Order.PFilter P, IsGeneric G 𝒟 := by
  constructor
  · intro hMA P _ _ _ hCCC 𝒟 h𝒟 hdense
    exact hMA hCCC 𝒟 h𝒟 hdense
  · intro hsmall P _ _ hCCC 𝒟 h𝒟 hdense
    obtain ⟨Q, hQne, hQcard, _, hQccc, hQdense⟩ :=
      exists_ccc_subposet_card_le hκ hCCC 𝒟 h𝒟 hdense
    have : Nonempty Q := hQne.to_subtype
    let 𝒟' : Set (Set Q) := (fun D => (Subtype.val : Q → P) ⁻¹' D) '' 𝒟
    have h𝒟'_card : #𝒟' ≤ κ := (Cardinal.mk_image_le).trans h𝒟
    have h𝒟'_dense : ∀ E ∈ 𝒟', IsDense E := by
      rintro _ ⟨D, hD, rfl⟩
      exact hQdense D hD
    obtain ⟨G₀, hG₀⟩ := hsmall hQcard hQccc 𝒟' h𝒟'_card h𝒟'_dense
    let S : Set P := { x : P | ∃ q ∈ G₀, q.1 ≤ x }
    have hS_pfilter : Order.IsPFilter S := by
      refine Order.IsPFilter.of_def ?_ ?_ ?_
      · obtain ⟨q, hq⟩ := G₀.nonempty
        exact ⟨q.1, q, hq, le_rfl⟩
      · rintro x ⟨qx, hqx, hqx_le⟩ y ⟨qy, hqy, hqy_le⟩
        obtain ⟨r, hrG, hrqx, hrqy⟩ := G₀.directed qx hqx qy hqy
        exact ⟨r.1, ⟨r, hrG, le_rfl⟩, show r.1 ≤ x from le_trans hrqx hqx_le,
          show r.1 ≤ y from le_trans hrqy hqy_le⟩
      · rintro x y hxy ⟨q, hq, hqx⟩
        exact ⟨q, hq, hqx.trans hxy⟩
    refine ⟨hS_pfilter.toPFilter, ?_⟩
    intro D hD
    obtain ⟨q, hqG, hqD⟩ := hG₀ ((Subtype.val : Q → P) ⁻¹' D) ⟨D, hD, rfl⟩
    exact ⟨q.1, ⟨q, hqG, le_rfl⟩, hqD⟩

/-! ### Finite Partial Function Forcing `Fn(I, J)` and `MA(κ) → κ < 2^{ℵ₀}` -/

/-- The forcing poset `Fn(I, J)` of finite partial functions from `I` to `J`, represented by
their finite functional graphs and ordered by reverse inclusion (`q ≤ p` iff `p.graph ⊆ q.graph`;
Kunen Ch. VII, Def. 5.1). -/
@[ext]
structure FinPartialFun (I J : Type*) where
  graph : Finset (I × J)
  functional : ∀ ⦃x y₁ y₂⦄, (x, y₁) ∈ graph → (x, y₂) ∈ graph → y₁ = y₂

namespace FinPartialFun

variable {I J : Type*}

instance : PartialOrder (FinPartialFun I J) where
  le q p := p.graph ⊆ q.graph
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h1 h2 := h2.trans h1
  le_antisymm _ _ h1 h2 := FinPartialFun.ext (Finset.Subset.antisymm h2 h1)

/-- The empty partial function (weakest condition). -/
def empty : FinPartialFun I J := ⟨∅, fun _ _ _ h => by simp at h⟩

instance : Nonempty (FinPartialFun I J) := ⟨empty⟩

instance : OrderTop (FinPartialFun I J) where
  top := empty
  le_top _ := Finset.empty_subset _

/-- The finite domain of a finite partial function. -/
def dom [DecidableEq I] (p : FinPartialFun I J) : Finset I :=
  p.graph.image Prod.fst

theorem mem_dom [DecidableEq I] {p : FinPartialFun I J} {x : I} :
    x ∈ p.dom ↔ ∃ y : J, (x, y) ∈ p.graph := by
  simp [dom]

/-- Extend `p` at a fresh point `x ∉ p.dom` with value `y`. -/
def extend [DecidableEq I] [DecidableEq J] (p : FinPartialFun I J) {x : I} (hx : x ∉ p.dom)
    (y : J) : FinPartialFun I J where
  graph := insert (x, y) p.graph
  functional := by
    intro a b₁ b₂ h₁ h₂
    simp only [Finset.mem_insert, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁
    · rcases h₂ with ⟨_, rfl⟩ | h₂
      · rfl
      · exact False.elim (hx (mem_dom.mpr ⟨b₂, h₂⟩))
    · rcases h₂ with ⟨rfl, rfl⟩ | h₂
      · exact False.elim (hx (mem_dom.mpr ⟨b₁, h₁⟩))
      · exact p.functional h₁ h₂

theorem extend_le [DecidableEq I] [DecidableEq J] (p : FinPartialFun I J) {x : I} (hx : x ∉ p.dom)
    (y : J) : p.extend hx y ≤ p :=
  Finset.subset_insert _ _

theorem mem_extend_graph [DecidableEq I] [DecidableEq J] (p : FinPartialFun I J) {x : I}
    (hx : x ∉ p.dom) (y : J) : (x, y) ∈ (p.extend hx y).graph :=
  Finset.mem_insert_self _ _

/-- Two finite partial functions are compatible iff their graphs agree on all shared inputs. -/
theorem compatible_iff [DecidableEq I] [DecidableEq J] {p q : FinPartialFun I J} :
    Compatible p q ↔ ∀ x y₁ y₂, (x, y₁) ∈ p.graph → (x, y₂) ∈ q.graph → y₁ = y₂ := by
  constructor
  · rintro ⟨r, hrp, hrq⟩ x y₁ y₂ hp hq
    exact r.functional (hrp hp) (hrq hq)
  · intro hagree
    refine ⟨⟨p.graph ∪ q.graph, ?_⟩, Finset.subset_union_left, Finset.subset_union_right⟩
    intro x y₁ y₂ h₁ h₂
    simp only [Finset.mem_union] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact p.functional h₁ h₂
    · exact hagree x y₁ y₂ h₁ h₂
    · exact (hagree x y₂ y₁ h₂ h₁).symm
    · exact q.functional h₁ h₂

instance [Countable I] [Countable J] : Countable (FinPartialFun I J) :=
  Function.Injective.countable (f := FinPartialFun.graph)
    (fun _ _ h => FinPartialFun.ext h)

end FinPartialFun

/-- **Failure of Martin's Axiom at the continuum** (Kunen Ch. II, §2, Example 5 & Lemma 2.6(b);
Jech Ch. 16, Ex. 16.10):
`¬ MartinAxiom (2 ^ ℵ₀)`, proved using Cohen forcing `FinPartialFun ℕ Bool`. -/
theorem not_martinAxiom_continuum : ¬ MartinAxiom.{u} (2 ^ ℵ₀) := by
  intro hMA
  have hlift : Cardinal.lift.{u} (2 ^ ℵ₀ : Cardinal.{0}) = (2 ^ ℵ₀ : Cardinal.{u}) := by
    simp
  have hMA0 : MartinAxiom.{0} (2 ^ ℵ₀) :=
    MartinAxiom.downLift.{u} (hlift.symm ▸ hMA)
  let P := FinPartialFun ℕ Bool
  have hCCC : IsCCC P := isCCC_of_countable
  let E : ℕ → Set P := fun n => { p : P | n ∈ p.dom }
  let D : (ℕ → Bool) → Set P := fun f => { p : P | ∃ n, (n, !(f n)) ∈ p.graph }
  let 𝒟 : Set (Set P) := Set.range E ∪ Set.range D
  have h𝒟_card : #𝒟 ≤ (2 ^ ℵ₀ : Cardinal.{0}) := by
    have hE : #(Set.range E) ≤ (2 ^ ℵ₀ : Cardinal.{0}) := by
      calc #(Set.range E) ≤ #ℕ := Cardinal.mk_range_le
        _ = ℵ₀ := Cardinal.mk_denumerable ℕ
        _ ≤ 2 ^ ℵ₀ := le_of_lt (Cardinal.cantor ℵ₀)
    have hD : #(Set.range D) ≤ (2 ^ ℵ₀ : Cardinal.{0}) := by
      calc #(Set.range D) ≤ #(ℕ → Bool) := Cardinal.mk_range_le
        _ = 2 ^ ℵ₀ := by
          rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_bool,
            Cardinal.mk_denumerable]
          simp
    calc #𝒟 ≤ #(Set.range E) + #(Set.range D) := Cardinal.mk_union_le _ _
      _ ≤ 2 ^ ℵ₀ + 2 ^ ℵ₀ := add_le_add hE hD
      _ = 2 ^ ℵ₀ := Cardinal.add_eq_self (le_of_lt (Cardinal.cantor ℵ₀))
  have h𝒟_dense : ∀ S ∈ 𝒟, IsDense S := by
    rintro S (⟨n, rfl⟩ | ⟨f, rfl⟩) p
    · by_cases hn : n ∈ p.dom
      · exact ⟨p, hn, le_rfl⟩
      · exact ⟨p.extend hn false, FinPartialFun.mem_dom.mpr ⟨false, p.mem_extend_graph hn false⟩,
          p.extend_le hn false⟩
    · obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset p.dom
      exact ⟨p.extend hn (!(f n)), ⟨n, p.mem_extend_graph hn (!(f n))⟩, p.extend_le hn (!(f n))⟩
  obtain ⟨G, hG⟩ := hMA0 hCCC 𝒟 h𝒟_card h𝒟_dense
  have hex : ∀ n : ℕ, ∃ p ∈ G, ∃ b : Bool, (n, b) ∈ p.graph := by
    intro n
    obtain ⟨p, hpG, hpE⟩ := hG (E n) (Or.inl ⟨n, rfl⟩)
    obtain ⟨b, hb⟩ := FinPartialFun.mem_dom.mp hpE
    exact ⟨p, hpG, b, hb⟩
  let g : ℕ → Bool := fun n => (hex n).choose_spec.2.choose
  have hg_mem : ∀ n : ℕ, ∃ p ∈ G, (n, g n) ∈ p.graph := fun n =>
    ⟨(hex n).choose, (hex n).choose_spec.1, (hex n).choose_spec.2.choose_spec⟩
  obtain ⟨p, hpG, n, hn_ne⟩ := hG (D g) (Or.inr ⟨g, rfl⟩)
  obtain ⟨q, hqG, hq_eq⟩ := hg_mem n
  obtain ⟨r, -, hrp, hrq⟩ := G.directed p hpG q hqG
  have h1 : (n, !(g n)) ∈ r.graph := hrp hn_ne
  have h2 : (n, g n) ∈ r.graph := hrq hq_eq
  have hcontra : (!g n) = g n :=
    FinPartialFun.functional r h1 h2
  cases h : g n <;> simp [h] at hcontra

set_option linter.dupNamespace false in
/-- `MA(κ)` implies `κ < 2 ^ ℵ₀` (Kunen Ch. II, Lemma 2.6(a)–(b); Jech Ch. 16, Ex. 16.10). -/
theorem MartinAxiom.lt_continuum {κ : Cardinal.{u}} (hMA : MartinAxiom κ) : κ < 2 ^ ℵ₀ := by
  by_contra hle
  push Not at hle
  exact not_martinAxiom_continuum (martinAxiom_mono hle hMA)

/-! ### Linked, Centered, σ-Linked, σ-Centered, and Knaster's Property -/

section ChainConditions

variable {P : Type*} [Preorder P]

/-- A subset `S ⊆ P` is **linked** if every two elements of `S` are compatible. -/
def IsLinked (S : Set P) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, Compatible p q

/-- A subset `S ⊆ P` is **centered** if every finite subset of `S` has a common lower bound. -/
def IsCentered (S : Set P) : Prop :=
  ∀ F : Finset P, (F : Set P) ⊆ S → ∃ r : P, ∀ p ∈ F, r ≤ p

/-- A preorder is **σ-linked** if it is a countable union of linked subsets. -/
def IsSigmaLinked (P : Type*) [Preorder P] : Prop :=
  ∃ f : ℕ → Set P, (⋃ n, f n) = Set.univ ∧ ∀ n, IsLinked (f n)

/-- A preorder is **σ-centered** if it is a countable union of centered subsets. -/
def IsSigmaCentered (P : Type*) [Preorder P] : Prop :=
  ∃ f : ℕ → Set P, (⋃ n, f n) = Set.univ ∧ ∀ n, IsCentered (f n)

/-- A preorder satisfies **Knaster's property (Property (K))** if every uncountable subset contains
an uncountable linked subset (Jech Ch. 15, Def. 15.13). -/
def IsKnaster (P : Type*) [Preorder P] : Prop :=
  ∀ A : Set P, ¬ A.Countable → ∃ B ⊆ A, ¬ B.Countable ∧ IsLinked B

theorem IsCentered.isLinked {S : Set P} (h : IsCentered S) : IsLinked S := by
  classical
  intro p hp q hq
  obtain ⟨r, hr⟩ := h {p, q} (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption)
  exact ⟨r, hr p (Finset.mem_insert_self _ _), hr q (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem IsSigmaCentered.isSigmaLinked (h : IsSigmaCentered P) : IsSigmaLinked P :=
  let ⟨f, hcov, hc⟩ := h
  ⟨f, hcov, fun n => (hc n).isLinked⟩

/-- Every σ-linked preorder satisfies Knaster's property. -/
theorem IsSigmaLinked.isKnaster (h : IsSigmaLinked P) : IsKnaster P := by
  obtain ⟨f, hcov, hlink⟩ := h
  intro A hA
  have hunion : A = ⋃ n, A ∩ f n := by
    rw [← Set.inter_iUnion, hcov, Set.inter_univ]
  by_contra hno
  push Not at hno
  have hcount : ∀ n, (A ∩ f n).Countable := by
    intro n
    by_contra hnc
    exact hno (A ∩ f n) Set.inter_subset_left hnc
      (fun p hp q hq => hlink n p hp.2 q hq.2)
  exact hA (hunion ▸ Set.countable_iUnion hcount)

/-- Knaster's property implies the countable chain condition. -/
theorem IsKnaster.isCCC (h : IsKnaster P) : IsCCC P := by
  intro A hA
  by_contra hunc
  obtain ⟨B, hBA, hBunc, hBlink⟩ := h A hunc
  have hBsub : B.Subsingleton := by
    intro p hp q hq
    by_contra hne
    exact hA (hBA hp) (hBA hq) hne (hBlink p hp q hq)
  exact hBunc hBsub.countable

theorem IsSigmaLinked.isCCC (h : IsSigmaLinked P) : IsCCC P :=
  h.isKnaster.isCCC

theorem IsSigmaCentered.isCCC (h : IsSigmaCentered P) : IsCCC P :=
  h.isSigmaLinked.isCCC

theorem isKnaster_of_countable [Countable P] : IsKnaster P :=
  fun A hA => False.elim (hA (Set.to_countable A))

/-- Knaster's property is preserved under binary products (Jech Ch. 15, Lemma 15.14). -/
theorem IsKnaster.prod {Q : Type*} [Preorder Q] (hP : IsKnaster P) (hQ : IsKnaster Q) :
    IsKnaster (P × Q) := by
  intro A hA
  by_cases h1 : (Prod.fst '' A).Countable
  · have hA_eq : A = ⋃ p ∈ Prod.fst '' A, A ∩ (Prod.fst ⁻¹' {p}) := by
      ext ⟨p, q⟩
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨p, ⟨⟨p, q⟩, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    have hex : ∃ p ∈ Prod.fst '' A, ¬ (A ∩ (Prod.fst ⁻¹' {p})).Countable := by
      by_contra hall
      push Not at hall
      exact hA (hA_eq ▸ h1.biUnion hall)
    obtain ⟨p, -, hslice⟩ := hex
    let S := A ∩ (Prod.fst ⁻¹' {p})
    have hinj : Set.InjOn Prod.snd S := by
      rintro ⟨p₁, q₁⟩ ⟨_, rfl⟩ ⟨p₂, q₂⟩ ⟨_, rfl⟩ heq
      exact congrArg (Prod.mk _) heq
    have hS_snd : ¬ (Prod.snd '' S).Countable := fun hc =>
      hslice (Set.countable_of_injective_of_countable_image hinj hc)
    obtain ⟨B₂, hB₂sub, hB₂unc, hB₂link⟩ := hQ (Prod.snd '' S) hS_snd
    let B := (fun q => (p, q)) '' B₂
    refine ⟨B, ?_, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨⟨p', q'⟩, ⟨hpqA, hp'⟩, rfl⟩ := hB₂sub hq
      have : p' = p := hp'
      subst this
      exact hpqA
    · intro hc
      exact hB₂unc (Set.countable_of_injective_of_countable_image
        (Function.Injective.injOn fun _ _ h => (Prod.mk.inj h).2) hc)
    · rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
      obtain ⟨r, hr₁, hr₂⟩ := hB₂link q₁ hq₁ q₂ hq₂
      exact ⟨(p, r), ⟨le_rfl, hr₁⟩, ⟨le_rfl, hr₂⟩⟩
  · obtain ⟨B₁, hB₁sub, hB₁unc, hB₁link⟩ := hP (Prod.fst '' A) h1
    choose g hgA hgfst using fun p : B₁ => hB₁sub p.2
    let A' : Set (P × Q) := Set.range g
    have hginj : Function.Injective g := by
      intro x y heq
      apply Subtype.ext
      rw [← hgfst x, ← hgfst y, heq]
    have hA'_unc : ¬ A'.Countable := by
      intro hc
      have : Countable A' := hc.to_subtype
      have : Countable B₁ := Function.Injective.countable
        (f := fun x : B₁ => (⟨g x, ⟨x, rfl⟩⟩ : A'))
        (fun x y h => hginj (congrArg Subtype.val h))
      exact hB₁unc (Set.countable_coe_iff.mp ‹Countable B₁›)
    by_cases h2 : (Prod.snd '' A').Countable
    · have hA'_eq : A' = ⋃ q ∈ Prod.snd '' A', A' ∩ (Prod.snd ⁻¹' {q}) := by
        ext ⟨p, q⟩
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => ⟨q, ⟨⟨p, q⟩, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      have hex : ∃ q ∈ Prod.snd '' A', ¬ (A' ∩ (Prod.snd ⁻¹' {q})).Countable := by
        by_contra hall
        push Not at hall
        exact hA'_unc (hA'_eq ▸ h2.biUnion hall)
      obtain ⟨q, -, hslice⟩ := hex
      refine ⟨A' ∩ (Prod.snd ⁻¹' {q}), ?_, hslice, ?_⟩
      · rintro _ ⟨⟨x, rfl⟩, _⟩
        exact hgA x
      · rintro _ ⟨⟨x, rfl⟩, hx⟩ _ ⟨⟨y, rfl⟩, hy⟩
        have hx1 : (g x).1 ∈ B₁ := (hgfst x).symm ▸ x.2
        have hy1 : (g y).1 ∈ B₁ := (hgfst y).symm ▸ y.2
        obtain ⟨r, hrx, hry⟩ := hB₁link _ hx1 _ hy1
        have hxq : (g x).2 = q := hx
        have hyq : (g y).2 = q := hy
        exact ⟨(r, q), ⟨hrx, hxq ▸ le_rfl⟩, ⟨hry, hyq ▸ le_rfl⟩⟩
    · obtain ⟨B₂, hB₂sub, hB₂unc, hB₂link⟩ := hQ (Prod.snd '' A') h2
      choose h hhA' hhsnd using fun q : B₂ => hB₂sub q.2
      have hhinj : Function.Injective h := by
        intro x y heq
        apply Subtype.ext
        rw [← hhsnd x, ← hhsnd y, heq]
      refine ⟨Set.range h, ?_, ?_, ?_⟩
      · rintro _ ⟨q, rfl⟩
        obtain ⟨x, hx⟩ := hhA' q
        exact hx ▸ hgA x
      · intro hc
        have : Countable (Set.range h) := hc.to_subtype
        have : Countable B₂ := Function.Injective.countable
          (f := fun q : B₂ => (⟨h q, ⟨q, rfl⟩⟩ : Set.range h))
          (fun x y he => hhinj (congrArg Subtype.val he))
        exact hB₂unc (Set.countable_coe_iff.mp ‹Countable B₂›)
      · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩
        obtain ⟨x₁, hx₁⟩ := hhA' q₁
        obtain ⟨x₂, hx₂⟩ := hhA' q₂
        have hp₁ : (h q₁).1 ∈ B₁ := hx₁ ▸ (hgfst x₁).symm ▸ x₁.2
        have hp₂ : (h q₂).1 ∈ B₁ := hx₂ ▸ (hgfst x₂).symm ▸ x₂.2
        obtain ⟨r₁, hr₁x, hr₁y⟩ := hB₁link _ hp₁ _ hp₂
        have hq₁ : (h q₁).2 ∈ B₂ := (hhsnd q₁).symm ▸ q₁.2
        have hq₂ : (h q₂).2 ∈ B₂ := (hhsnd q₂).symm ▸ q₂.2
        obtain ⟨r₂, hr₂x, hr₂y⟩ := hB₂link _ hq₁ _ hq₂
        exact ⟨(r₁, r₂), ⟨hr₁x, hr₂x⟩, ⟨hr₁y, hr₂y⟩⟩

/-- Knaster's property transfers across order isomorphisms. -/
theorem IsKnaster.of_orderIso {Q : Type*} [Preorder Q] (e : P ≃o Q) (hP : IsKnaster P) :
    IsKnaster Q := by
  intro A hA
  have hpre : ¬ (e.symm '' A).Countable := fun hc =>
    hA (Set.countable_of_injective_of_countable_image e.symm.injective.injOn hc)
  obtain ⟨B, hBsub, hBunc, hBlink⟩ := hP (e.symm '' A) hpre
  refine ⟨e '' B, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hqA, rfl⟩ := hBsub hp
    simpa using hqA
  · intro hc
    exact hBunc (Set.countable_of_injective_of_countable_image e.injective.injOn hc)
  · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
    obtain ⟨r, hr₁, hr₂⟩ := hBlink p₁ hp₁ p₂ hp₂
    exact ⟨e r, e.monotone hr₁, e.monotone hr₂⟩

/-- Every finite product of Knaster preorders over a `Finset` satisfies Knaster's property. -/
theorem isKnaster_pi_finset {ι : Type*} [DecidableEq ι] {Q : ι → Type*}
    [∀ i, Preorder (Q i)] (hQ : ∀ i, IsKnaster (Q i)) (s : Finset ι) :
    IsKnaster ((i : s) → Q i) := by
  induction s using Finset.induction_on with
  | empty =>
    have : Subsingleton ((i : (∅ : Finset ι)) → Q i) :=
      ⟨fun f g => funext fun i => False.elim (Finset.notMem_empty i.1 i.2)⟩
    exact isKnaster_of_countable
  | @insert a s ha ih =>
    let e : (Q a × ((i : s) → Q i)) ≃o ((i : (insert a s : Finset ι)) → Q i) :=
      { toFun := fun pq i =>
          if h : i.1 = a then cast (congrArg Q h.symm) pq.1
          else pq.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        invFun := fun f =>
          (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        left_inv := by
          rintro ⟨x, f⟩
          apply Prod.ext
          · simp
          · funext ⟨i, hi⟩
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            simp [hne]
        right_inv := by
          intro f
          funext ⟨i, hi⟩
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        map_rel_iff' := by
          rintro ⟨x₁, f₁⟩ ⟨x₂, f₂⟩
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · simpa using h ⟨a, Finset.mem_insert_self a s⟩
            · intro ⟨i, hi⟩
              have hne : i ≠ a := fun he => ha (he ▸ hi)
              simpa [hne] using h ⟨i, Finset.mem_insert_of_mem hi⟩
          · rintro ⟨hx, hf⟩ ⟨i, hi⟩
            by_cases h : i = a
            · subst h; simp [hx]
            · simpa [h] using hf ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩ }
    exact (IsKnaster.prod (hQ a) ih).of_orderIso e

end ChainConditions

/-! ### Finite-Support Products and `Fn(I, J)` via the Δ-System Lemma -/

/-- The **finite-support product** of a family of preorders with top elements (`1`), ordered
pointwise (Jech Ch. 15, Def. 15.10). -/
@[ext]
structure FinSuppProd {ι : Type*} (P : ι → Type*) [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] where
  toFun : (i : ι) → P i
  finite_support : { i : ι | toFun i ≠ ⊤ }.Finite

namespace FinSuppProd

variable {ι : Type*} {P : ι → Type*} [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]

instance : Preorder (FinSuppProd P) where
  le p q := ∀ i, p.toFun i ≤ q.toFun i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 i := (h1 i).trans (h2 i)

/-- The finite support of a condition in `FinSuppProd P`. -/
noncomputable def support (p : FinSuppProd P) : Finset ι :=
  p.finite_support.toFinset

theorem mem_support_iff (p : FinSuppProd P) (i : ι) :
    i ∈ p.support ↔ p.toFun i ≠ ⊤ := by
  simp [support]

theorem eq_top_of_notMem_support (p : FinSuppProd P) {i : ι} (hi : i ∉ p.support) :
    p.toFun i = ⊤ := by
  by_contra hne
  exact hi ((p.mem_support_iff i).mpr hne)

end FinSuppProd

/-- **Finite-support products of Knaster posets satisfy Knaster's property** (Jech Ch. 15,
Thm. 15.15), proved via the uncountable finite-set Δ-system lemma
(`delta_system_lemma_uncountable`). -/
theorem isKnaster_finSuppProd {ι : Type u} {P : ι → Type u}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]
    (hP : ∀ i, IsKnaster (P i)) :
    IsKnaster (FinSuppProd P) := by
  classical
  intro A hA
  let supp : FinSuppProd P → Finset ι := FinSuppProd.support
  have extract_from_root :
      ∀ (S : Set (FinSuppProd P)) (r : Finset ι),
        ¬ S.Countable →
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.support ∩ q.support ⊆ r) →
        ∃ B ⊆ S, ¬ B.Countable ∧ IsLinked B := by
    intro S r hSunc hroot
    let restr : FinSuppProd P → ((i : r) → P i) := fun p i => p.toFun i.1
    by_cases himg : (restr '' S).Countable
    · have hS_eq : S = ⋃ f ∈ restr '' S, S ∩ (restr ⁻¹' {f}) := by
        ext p
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hp => ⟨restr p, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      have hex : ∃ f ∈ restr '' S, ¬ (S ∩ (restr ⁻¹' {f})).Countable := by
        by_contra hall
        push Not at hall
        exact hSunc (hS_eq ▸ himg.biUnion hall)
      obtain ⟨f, -, hslice⟩ := hex
      refine ⟨S ∩ (restr ⁻¹' {f}), Set.inter_subset_left, hslice, ?_⟩
      rintro p ⟨hpS, hpf⟩ q ⟨hqS, hqf⟩
      by_cases hpq : p = q
      · exact hpq ▸ Compatible.refl p
      · let w : (i : ι) → P i := fun i =>
          if i ∈ p.support then p.toFun i else q.toFun i
        have hw_fin : { i : ι | w i ≠ ⊤ }.Finite := by
          apply (p.finite_support.union q.finite_support).subset
          intro i hi
          simp only [Set.mem_ofPred_eq, w] at hi
          by_cases hip : i ∈ p.support
          · exact Or.inl ((p.mem_support_iff i).mp hip)
          · rw [ite_eq_right_iff.mpr (fun h => False.elim (hip h))] at hi
            exact Or.inr hi
        refine ⟨⟨w, hw_fin⟩, ?_, ?_⟩
        · intro i
          simp only [w]
          split_ifs with hip
          · exact le_rfl
          · rw [p.eq_top_of_notMem_support hip]; exact le_top
        · intro i
          simp only [w]
          split_ifs with hip
          · by_cases hiq : i ∈ q.support
            · have hir : i ∈ r := hroot p hpS q hqS hpq (Finset.mem_inter.mpr ⟨hip, hiq⟩)
              have heq : p.toFun i = q.toFun i := by
                have h1 : restr p ⟨i, hir⟩ = f ⟨i, hir⟩ := congrFun hpf ⟨i, hir⟩
                have h2 : restr q ⟨i, hir⟩ = f ⟨i, hir⟩ := congrFun hqf ⟨i, hir⟩
                exact h1.trans h2.symm
              exact le_of_eq heq
            · rw [q.eq_top_of_notMem_support hiq]; exact le_top
          · exact le_rfl
    · obtain ⟨C, hCsub, hCunc, hClink⟩ := isKnaster_pi_finset hP r (restr '' S) himg
      choose g hgS hgrestr using fun f : C => hCsub f.2
      have hginj : Function.Injective g := by
        intro x y heq
        apply Subtype.ext
        rw [← hgrestr x, ← hgrestr y, heq]
      refine ⟨Set.range g, ?_, ?_, ?_⟩
      · rintro _ ⟨f, rfl⟩
        exact hgS f
      · intro hc
        have : Countable (Set.range g) := hc.to_subtype
        have : Countable C := Function.Injective.countable
          (f := fun f : C => (⟨g f, ⟨f, rfl⟩⟩ : Set.range g))
          (fun x y he => hginj (congrArg Subtype.val he))
        exact hCunc (Set.countable_coe_iff.mp ‹Countable C›)
      · rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩
        by_cases hf : f₁ = f₂
        · exact hf ▸ Compatible.refl _
        · have hgp : g f₁ ≠ g f₂ := fun he => hf (hginj he)
          have h1 : restr (g f₁) ∈ C := (hgrestr f₁).symm ▸ f₁.2
          have h2 : restr (g f₂) ∈ C := (hgrestr f₂).symm ▸ f₂.2
          obtain ⟨u, hu₁, hu₂⟩ := hClink _ h1 _ h2
          let w : (i : ι) → P i := fun i =>
            if hi : i ∈ r then u ⟨i, hi⟩
            else if i ∈ (g f₁).support then (g f₁).toFun i
            else (g f₂).toFun i
          have hw_fin : { i : ι | w i ≠ ⊤ }.Finite := by
            apply ((r.finite_toSet.union (g f₁).finite_support).union (g f₂).finite_support).subset
            intro i hi
            simp only [Set.mem_ofPred_eq, w] at hi
            by_cases hir : i ∈ r
            · exact Or.inl (Or.inl hir)
            · simp only [hir, ↓reduceDIte] at hi
              by_cases h1s : i ∈ (g f₁).support
              · exact Or.inl (Or.inr (((g f₁).mem_support_iff i).mp h1s))
              · simp only [h1s, ↓reduceIte] at hi
                exact Or.inr hi
          refine ⟨⟨w, hw_fin⟩, ?_, ?_⟩
          · intro i
            simp only [w]
            split_ifs with hir h1s
            · exact hu₁ ⟨i, hir⟩
            · exact le_rfl
            · rw [(g f₁).eq_top_of_notMem_support h1s]; exact le_top
          · intro i
            simp only [w]
            split_ifs with hir h1s
            · exact hu₂ ⟨i, hir⟩
            · have h2ns : i ∉ (g f₂).support := fun h2s =>
                hir (hroot (g f₁) (hgS f₁) (g f₂) (hgS f₂) hgp (Finset.mem_inter.mpr ⟨h1s, h2s⟩))
              rw [(g f₂).eq_top_of_notMem_support h2ns]; exact le_top
            · exact le_rfl
  by_cases hsupp : (supp '' A).Countable
  · have hA_eq : A = ⋃ s ∈ supp '' A, A ∩ (supp ⁻¹' {s}) := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hp => ⟨supp p, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
    have hex : ∃ s ∈ supp '' A, ¬ (A ∩ (supp ⁻¹' {s})).Countable := by
      by_contra hall
      push Not at hall
      exact hA (hA_eq ▸ hsupp.biUnion hall)
    obtain ⟨s, -, hslice⟩ := hex
    obtain ⟨B, hBsub, hBunc, hBlink⟩ :=
      extract_from_root (A ∩ (supp ⁻¹' {s})) s hslice (by
        rintro p ⟨_, hp⟩ q ⟨_, hq⟩ _
        have hp' : p.support = s := hp
        have hq' : q.support = s := hq
        rw [hp', hq', Finset.inter_self])
    exact ⟨B, hBsub.trans Set.inter_subset_left, hBunc, hBlink⟩
  · have hcard : ℵ₁ ≤ #(supp '' A) := by
      rw [Cardinal.aleph_one_le_iff]
      exact not_le.mp (fun hle => hsupp (Cardinal.le_aleph0_iff_set_countable.mp hle))
    obtain ⟨𝒢, r, h𝒢sub, h𝒢card, h𝒢ds⟩ := delta_system_lemma_uncountable hcard
    choose f hfA hfsupp using fun s : 𝒢 => h𝒢sub s.2
    have hfinj : Function.Injective f := by
      intro x y heq
      apply Subtype.ext
      rw [← hfsupp x, ← hfsupp y, heq]
    have hSunc : ¬ (Set.range f).Countable := by
      intro hc
      have : Countable (Set.range f) := hc.to_subtype
      have : Countable 𝒢 := Function.Injective.countable
        (f := fun s : 𝒢 => (⟨f s, ⟨s, rfl⟩⟩ : Set.range f))
        (fun x y he => hfinj (congrArg Subtype.val he))
      have hle : #𝒢 ≤ ℵ₀ := Cardinal.mk_le_aleph0
      exact not_lt_of_ge (h𝒢card.trans hle) Cardinal.aleph0_lt_aleph_one
    obtain ⟨B, hBsub, hBunc, hBlink⟩ :=
      extract_from_root (Set.range f) r hSunc (by
        rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hne
        have hsne : s₁.1 ≠ s₂.1 := fun h => hne (congrArg f (Subtype.ext h))
        have h1 : (f s₁).support = s₁.1 := hfsupp s₁
        have h2 : (f s₂).support = s₂.1 := hfsupp s₂
        rw [h1, h2, h𝒢ds s₁.1 s₁.2 s₂.1 s₂.2 hsne])
    refine ⟨B, ?_, hBunc, hBlink⟩
    rintro p hp
    obtain ⟨s, rfl⟩ := hBsub hp
    exact hfA s

/-- Every finite-support product of Knaster posets satisfies the countable chain condition
(Jech Ch. 15, Thm. 15.15 & Cor. 15.16). -/
theorem isCCC_finSuppProd {ι : Type u} {P : ι → Type u}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]
    (hP : ∀ i, IsKnaster (P i)) :
    IsCCC (FinSuppProd P) :=
  (isKnaster_finSuppProd hP).isCCC

/-- For any index type `I` and countable target `J`, the finite partial function forcing
`FinPartialFun I J` satisfies Knaster's property (the Δ-system argument of Kunen Ch. VII,
Lemma 5.4; cf. Kunen Ch. II, Ex. 20 and Jech Ch. 15, Cor. 15.16), proved via
`delta_system_lemma_uncountable`. -/
theorem isKnaster_finPartialFun {I : Type u} {J : Type*} [Countable J] :
    IsKnaster (FinPartialFun I J) := by
  classical
  intro A hA
  have extract_from_root :
      ∀ (S : Set (FinPartialFun I J)) (r : Finset I),
        ¬ S.Countable →
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.dom ∩ q.dom ⊆ r) →
        ∃ B ⊆ S, ¬ B.Countable ∧ IsLinked B := by
    intro S r hSunc hroot
    let restr : FinPartialFun I J → Finset (I × J) := fun p =>
      p.graph.filter (fun kv => kv.1 ∈ r)
    have hcount_img : (restr '' S).Countable := by
      have : Countable { kv : I × J // kv.1 ∈ r } := by
        let e : { kv : I × J // kv.1 ∈ r } ≃ r × J :=
          { toFun := fun x => (⟨x.1.1, x.2⟩, x.1.2)
            invFun := fun y => ⟨(y.1.1, y.2), y.1.2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        exact e.injective.countable
      let ψ : Finset { kv : I × J // kv.1 ∈ r } → Finset (I × J) :=
        Finset.map ⟨Subtype.val, Subtype.val_injective⟩
      refine (Set.countable_range ψ).mono ?_
      rintro _ ⟨p, -, rfl⟩
      refine ⟨(restr p).subtype (fun kv => kv.1 ∈ r), ?_⟩
      ext kv
      simp only [ψ, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Finset.mem_filter.mp h).2, h⟩⟩
    have hS_eq : S = ⋃ g ∈ restr '' S, S ∩ (restr ⁻¹' {g}) := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hp => ⟨restr p, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
    have hex : ∃ g ∈ restr '' S, ¬ (S ∩ (restr ⁻¹' {g})).Countable := by
      by_contra hall
      push Not at hall
      exact hSunc (hS_eq ▸ hcount_img.biUnion hall)
    obtain ⟨g, -, hslice⟩ := hex
    refine ⟨S ∩ (restr ⁻¹' {g}), Set.inter_subset_left, hslice, ?_⟩
    rintro p ⟨hpS, hpg⟩ q ⟨hqS, hqg⟩
    by_cases hpq : p = q
    · exact hpq ▸ Compatible.refl p
    · rw [FinPartialFun.compatible_iff]
      intro x y₁ y₂ h₁ h₂
      have hx : x ∈ r := hroot p hpS q hqS hpq
        (Finset.mem_inter.mpr ⟨FinPartialFun.mem_dom.mpr ⟨y₁, h₁⟩,
          FinPartialFun.mem_dom.mpr ⟨y₂, h₂⟩⟩)
      have h1g : (x, y₁) ∈ g := by
        have : (x, y₁) ∈ restr p := Finset.mem_filter.mpr ⟨h₁, hx⟩
        exact hpg ▸ this
      have h1q : (x, y₁) ∈ q.graph := by
        have : (x, y₁) ∈ restr q := hqg.symm ▸ h1g
        exact (Finset.mem_filter.mp this).1
      exact q.functional h1q h₂
  by_cases hdom : (FinPartialFun.dom '' A).Countable
  · have hA_eq : A = ⋃ d ∈ FinPartialFun.dom '' A, A ∩ (FinPartialFun.dom ⁻¹' {d}) := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hp => ⟨p.dom, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
    have hex : ∃ d ∈ FinPartialFun.dom '' A, ¬ (A ∩ (FinPartialFun.dom ⁻¹' {d})).Countable := by
      by_contra hall
      push Not at hall
      exact hA (hA_eq ▸ hdom.biUnion hall)
    obtain ⟨d, -, hslice⟩ := hex
    obtain ⟨B, hBsub, hBunc, hBlink⟩ :=
      extract_from_root (A ∩ (FinPartialFun.dom ⁻¹' {d})) d hslice (by
        rintro p ⟨_, hp⟩ q ⟨_, hq⟩ _
        have hp' : p.dom = d := hp
        have hq' : q.dom = d := hq
        rw [hp', hq', Finset.inter_self])
    exact ⟨B, hBsub.trans Set.inter_subset_left, hBunc, hBlink⟩
  · have hcard : ℵ₁ ≤ #(FinPartialFun.dom '' A) := by
      rw [Cardinal.aleph_one_le_iff]
      exact not_le.mp (fun hle => hdom (Cardinal.le_aleph0_iff_set_countable.mp hle))
    obtain ⟨𝒢, r, h𝒢sub, h𝒢card, h𝒢ds⟩ := delta_system_lemma_uncountable hcard
    choose f hfA hfdom using fun d : 𝒢 => h𝒢sub d.2
    have hfinj : Function.Injective f := by
      intro x y heq
      apply Subtype.ext
      rw [← hfdom x, ← hfdom y, heq]
    have hSunc : ¬ (Set.range f).Countable := by
      intro hc
      have : Countable (Set.range f) := hc.to_subtype
      have : Countable 𝒢 := Function.Injective.countable
        (f := fun d : 𝒢 => (⟨f d, ⟨d, rfl⟩⟩ : Set.range f))
        (fun x y he => hfinj (congrArg Subtype.val he))
      have hle : #𝒢 ≤ ℵ₀ := Cardinal.mk_le_aleph0
      exact not_lt_of_ge (h𝒢card.trans hle) Cardinal.aleph0_lt_aleph_one
    obtain ⟨B, hBsub, hBunc, hBlink⟩ :=
      extract_from_root (Set.range f) r hSunc (by
        rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩ hne
        have hdne : d₁.1 ≠ d₂.1 := fun h => hne (congrArg f (Subtype.ext h))
        have h1 : (f d₁).dom = d₁.1 := hfdom d₁
        have h2 : (f d₂).dom = d₂.1 := hfdom d₂
        rw [h1, h2, h𝒢ds d₁.1 d₁.2 d₂.1 d₂.2 hdne])
    refine ⟨B, ?_, hBunc, hBlink⟩
    rintro p hp
    obtain ⟨d, rfl⟩ := hBsub hp
    exact hfA d

/-- For any index type `I` and countable target `J`, `FinPartialFun I J` satisfies the countable
chain condition (Kunen Ch. VII, Lemma 5.4; Ch. II, Ex. 20). -/
theorem isCCC_finPartialFun {I : Type u} {J : Type*} [Countable J] :
    IsCCC (FinPartialFun I J) :=
  isKnaster_finPartialFun.isCCC

end TruthMines.Core.SetTheory.MartinAxiom
