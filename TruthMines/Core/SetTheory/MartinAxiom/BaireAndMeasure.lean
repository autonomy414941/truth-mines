/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact
public import TruthMines.Core.SetTheory.MartinAxiom.ForcingPosetAndMA

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Order.Ideal
import Mathlib.Topology.Separation.Regular

/-!
# Topological Characterization and Baire-Category / Measure Consequences of Martin's Axiom

This module develops the topological and measure-theoretic theory of Martin's Axiom following
Kunen (*Set Theory: An Introduction to Independence Proofs*, Ch. II, Thms. 2.13, 2.21, 2.22),
Jech (*Set Theory*, Ch. 16), and Fremlin (*Consequences of Martin's Axiom*):

- `IsCCCTopSpace`, `NonemptyOpen`, `isCCC_nonemptyOpen_iff`: ccc topological spaces and their
  equivalence with the forcing poset of nonempty open sets.
- `dense_compl_sUnion_of_isNowhereDense_of_compact_t2`,
  `sUnion_ne_univ_of_isNowhereDense_of_compact_t2`: under `MA(κ)`, no union of `≤ κ` nowhere dense
  sets covers (or even fails to have dense complement in) a compact Hausdorff ccc space.
- `RegCut`, `StoneReg`, `martinAxiom_iff_compact_t2_ccc`: **Topological characterization of
  `MA(κ)`** (Kunen Ch. II, Thm. 2.13): `MA(κ)` holds iff no nonempty compact Hausdorff ccc space
  is a union of `≤ κ` nowhere dense sets. The reverse direction constructs the Stone space of
  regular cuts of a closure subposet of cardinality `≤ κ`.
- `isMeagre_sUnion_of_isNowhereDense_of_secondCountable`,
  `isMeagre_sUnion_of_secondCountable`, `dense_compl_sUnion_of_isMeagre_of_baire`:
  **Baire category consequence of `MA(κ)`** (Kunen Ch. II, Thm. 2.21): in any second-countable
  space, a union of `≤ κ` meagre sets is meagre (and in any second-countable Baire space—such as
  a Polish or second-countable compact Hausdorff space—its complement is dense).
- `OpenMeasureLT`, `isCCC_openMeasureLT`, `measure_sUnion_eq_zero_of_outerRegular`,
  `volume_sUnion_eq_zero_real`: **Lebesgue measure consequence of `MA(κ)`** (Kunen Ch. II,
  Thm. 2.22): for any outer-regular Borel measure on a second-countable space (in particular
  Lebesgue measure `volume` on `ℝ`), a union of `≤ κ` null sets has measure `0`.
-/

@[expose] public section

set_option autoImplicit false

universe u

open Cardinal MeasureTheory Order Set TopologicalSpace
open scoped ENNReal Topology

namespace TruthMines.Core.SetTheory.MartinAxiom

private lemma exists_open_closure_subset {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U := by
  obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCU⟩ := (closed_nhds_basis x).mem_iff.mp hU
  obtain ⟨V, hVC, hVopen, hxV⟩ := mem_nhds_iff.mp hC_nhds
  exact ⟨V, hVopen, hxV, (closure_minimal hVC hC_closed).trans hCU⟩

/-! ### CCC Topological Spaces and Nonempty Open Sets -/

/-- A topological space `X` satisfies the **countable chain condition (ccc)** if every family of
pairwise disjoint nonempty open subsets of `X` is countable. -/
def IsCCCTopSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.Pairwise Disjoint → 𝒰.Countable

/-- The forcing poset of nonempty open subsets of `X`, ordered by inclusion (`U ≤ V ↔ U ⊆ V`). -/
abbrev NonemptyOpen (X : Type*) [TopologicalSpace X] :=
  { U : Set X // IsOpen U ∧ U.Nonempty }

theorem compatible_nonemptyOpen_iff {X : Type*} [TopologicalSpace X] {U V : NonemptyOpen X} :
    Compatible U V ↔ (U.1 ∩ V.1).Nonempty := by
  constructor
  · rintro ⟨W, hWU, hWV⟩
    obtain ⟨x, hxW⟩ := W.2.2
    exact ⟨x, hWU hxW, hWV hxW⟩
  · intro hne
    exact ⟨⟨U.1 ∩ V.1, U.2.1.inter V.2.1, hne⟩, Set.inter_subset_left, Set.inter_subset_right⟩

/-- A topological space `X` is ccc iff its poset `NonemptyOpen X` is ccc. -/
theorem isCCC_nonemptyOpen_iff {X : Type*} [TopologicalSpace X] :
    IsCCC (NonemptyOpen X) ↔ IsCCCTopSpace X := by
  constructor
  · intro hCCC 𝒰 hopen hdisj
    let A : Set (NonemptyOpen X) := { U : NonemptyOpen X | U.1 ∈ 𝒰 }
    have hA : IsForcingAntichain A := by
      intro U hU V hV hne hc
      have hne' : U.1 ≠ V.1 := fun h => hne (Subtype.ext h)
      obtain ⟨x, hxU, hxV⟩ := compatible_nonemptyOpen_iff.mp hc
      exact Set.disjoint_left.mp (hdisj hU hV hne') hxU hxV
    have hAcount : A.Countable := hCCC A hA
    have hsurj : Subtype.val '' A = 𝒰 := by
      ext U
      simp only [Set.mem_image, A, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hU⟩ => hU, fun hU => ⟨hopen U hU, hU⟩⟩
    exact hsurj ▸ hAcount.image Subtype.val
  · intro hTop A hA
    let 𝒰 : Set (Set X) := Subtype.val '' A
    have hopen : ∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty := by
      rintro _ ⟨U, -, rfl⟩
      exact U.2
    have hdisj : 𝒰.Pairwise Disjoint := by
      rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne
      have hne' : U ≠ V := fun h => hne (congrArg Subtype.val h)
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro x ⟨hxU, hxV⟩
      exact hA hU hV hne' (compatible_nonemptyOpen_iff.mpr ⟨x, hxU, hxV⟩)
    have h𝒰count : 𝒰.Countable := hTop 𝒰 hopen hdisj
    have : Countable 𝒰 := h𝒰count.to_subtype
    have : Countable A := Function.Injective.countable
      (f := fun U : A => (⟨U.1.1, ⟨U.1, U.2, rfl⟩⟩ : 𝒰))
      (fun U V h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : 𝒰 → Set X) h)))
    exact Set.countable_coe_iff.mp ‹Countable A›

/-- Every second-countable topological space satisfies the countable chain condition. -/
theorem isCCCTopSpace_of_secondCountable (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] : IsCCCTopSpace X := by
  intro 𝒰 hopen hdisj
  obtain ⟨ℬ, hℬcount, -, hℬbasis⟩ := TopologicalSpace.exists_countable_basis X
  have hex : ∀ U : 𝒰, ∃ B ∈ ℬ, B.Nonempty ∧ B ⊆ U.1 := by
    intro U
    obtain ⟨x, hxU⟩ := (hopen U.1 U.2).2
    obtain ⟨B, hBℬ, hxB, hBU⟩ := hℬbasis.mem_nhds_iff.mp ((hopen U.1 U.2).1.mem_nhds hxU)
    exact ⟨B, hBℬ, ⟨x, hxB⟩, hBU⟩
  choose f hfℬ hfne hfsub using hex
  have hfinj : Function.Injective f := by
    intro U V heq
    by_contra hne
    have hne' : U.1 ≠ V.1 := fun h => hne (Subtype.ext h)
    obtain ⟨x, hx⟩ := hfne U
    have hxU : x ∈ U.1 := hfsub U hx
    have hxV : x ∈ V.1 := hfsub V (heq ▸ hx)
    exact Set.disjoint_left.mp (hdisj U.2 V.2 hne') hxU hxV
  have : Countable ℬ := hℬcount.to_subtype
  have : Countable 𝒰 := Function.Injective.countable
    (f := fun U : 𝒰 => (⟨f U, hfℬ U⟩ : ℬ))
    (fun U V h => hfinj (congrArg Subtype.val h))
  exact Set.countable_coe_iff.mp ‹Countable 𝒰›

/-! ### Direction 1: `MA(κ)` Implies Compact Hausdorff CCC Spaces Are Not `≤ κ`-Meagre -/

/-- Under `MA(κ)`, the complement of any union of `≤ κ` nowhere dense subsets of a compact
Hausdorff ccc space is dense (Kunen Ch. II, Thm. 2.13, forward direction). -/
theorem dense_compl_sUnion_of_isNowhereDense_of_compact_t2 {X : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hCCC : IsCCCTopSpace X) {κ : Cardinal.{u}} (hMA : MartinAxiom κ)
    {ℱ : Set (Set X)} (hℱ_card : #ℱ ≤ κ) (hℱ_nwd : ∀ N ∈ ℱ, IsNowhereDense N) :
    Dense (⋃₀ ℱ)ᶜ := by
  rw [dense_iff_inter_open]
  intro U₀ hU₀_open hU₀_ne
  obtain ⟨x₀, hx₀⟩ := hU₀_ne
  obtain ⟨V₀, hV₀_open, hx₀V₀, hV₀_cl⟩ := exists_open_closure_subset (hU₀_open.mem_nhds hx₀)
  let p₀ : NonemptyOpen X := ⟨V₀, hV₀_open, ⟨x₀, hx₀V₀⟩⟩
  let D : Set X → Set (NonemptyOpen X) := fun N =>
    { U : NonemptyOpen X | Disjoint (closure U.1) N }
  let 𝒟 : Set (Set (NonemptyOpen X)) := D '' ℱ
  have h𝒟_card : #𝒟 ≤ κ := (Cardinal.mk_image_le).trans hℱ_card
  have h𝒟_dense : ∀ E ∈ 𝒟, IsDense E := by
    rintro _ ⟨N, hN, rfl⟩ W
    have hnotSub : ¬ W.1 ⊆ closure N := by
      intro hsub
      have hsub_int : W.1 ⊆ interior (closure N) := interior_maximal hsub W.2.1
      rw [hℱ_nwd N hN] at hsub_int
      obtain ⟨x, hx⟩ := W.2.2
      exact hsub_int hx
    obtain ⟨x, hxW, hxncl⟩ := Set.not_subset.mp hnotSub
    have hopen_diff : IsOpen (W.1 \ closure N) := W.2.1.sdiff isClosed_closure
    obtain ⟨U, hU_open, hxU, hU_cl⟩ :=
      exists_open_closure_subset (hopen_diff.mem_nhds ⟨hxW, hxncl⟩)
    refine ⟨⟨U, hU_open, ⟨x, hxU⟩⟩, ?_, ?_⟩
    · change Disjoint (closure U) N
      rw [Set.disjoint_left]
      intro y hyU hyN
      exact (hU_cl hyU).2 (subset_closure hyN)
    · exact subset_closure.trans (hU_cl.trans Set.sdiff_subset)
  obtain ⟨G, hp₀G, hG⟩ := hMA.exists_generic_mem (isCCC_nonemptyOpen_iff.mpr hCCC) p₀ 𝒟 h𝒟_card h𝒟_dense
  have hdir : Directed (· ⊇ ·) (fun U : G => closure U.1.1) := by
    intro U V
    obtain ⟨W, hWG, hWU, hWV⟩ := G.directed U.1 U.2 V.1 V.2
    exact ⟨⟨W, hWG⟩, closure_mono hWU, closure_mono hWV⟩
  have hne_cl : ∀ U : G, (closure U.1.1).Nonempty := fun U => U.1.2.2.closure
  have hcomp_cl : ∀ U : G, IsCompact (closure U.1.1) := fun _ => isClosed_closure.isCompact
  have hclosed_cl : ∀ U : G, IsClosed (closure U.1.1) := fun _ => isClosed_closure
  have : Nonempty G := ⟨⟨p₀, hp₀G⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun U : G => closure U.1.1) hdir hne_cl hcomp_cl hclosed_cl
  refine ⟨x, ?_, ?_⟩
  · exact hV₀_cl (Set.mem_iInter.mp hx ⟨p₀, hp₀G⟩)
  · intro hxU
    obtain ⟨N, hN, hxN⟩ := Set.mem_sUnion.mp hxU
    obtain ⟨U, hUG, hUdisj⟩ := hG (D N) ⟨N, hN, rfl⟩
    exact Set.disjoint_left.mp hUdisj (Set.mem_iInter.mp hx ⟨U, hUG⟩) hxN

/-- Under `MA(κ)`, no nonempty compact Hausdorff ccc space is covered by `≤ κ` nowhere dense sets
(Kunen Ch. II, Thm. 2.13, forward direction). -/
theorem sUnion_ne_univ_of_isNowhereDense_of_compact_t2 {X : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hCCC : IsCCCTopSpace X) {κ : Cardinal.{u}} (hMA : MartinAxiom κ)
    {ℱ : Set (Set X)} (hℱ_card : #ℱ ≤ κ) (hℱ_nwd : ∀ N ∈ ℱ, IsNowhereDense N) :
    ⋃₀ ℱ ≠ Set.univ := by
  intro huniv
  have hdense := dense_compl_sUnion_of_isNowhereDense_of_compact_t2 hCCC hMA hℱ_card hℱ_nwd
  rw [huniv, Set.compl_univ] at hdense
  obtain ⟨x⟩ := ‹Nonempty X›
  have := hdense x
  simp at this

/-- Under `MA(κ)`, the complement of any union of `≤ κ` meagre subsets of a compact Hausdorff ccc
space is dense (without requiring second-countability). -/
theorem dense_compl_sUnion_of_isMeagre_of_compact_t2 {X : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hCCC : IsCCCTopSpace X) {κ : Cardinal.{u}} (hMA : MartinAxiom κ)
    {ℱ : Set (Set X)} (hℱ_card : #ℱ ≤ κ) (hℱ_meagre : ∀ M ∈ ℱ, IsMeagre M) :
    Dense (⋃₀ ℱ)ᶜ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱne
  · simp [dense_univ]
  · by_cases hκ : κ < ℵ₀
    · have hℱ_count : ℱ.Countable :=
        Cardinal.le_aleph0_iff_set_countable.mp (hℱ_card.trans (le_of_lt hκ))
      have hm : IsMeagre (⋃₀ ℱ) := by
        rw [Set.sUnion_eq_biUnion]
        exact isMeagre_biUnion hℱ_count hℱ_meagre
      exact dense_of_mem_residual hm
    · push Not at hκ
      have : Nonempty ℱ := hℱne.to_subtype
      choose S hSnwd hScount hSsub using
        fun M : ℱ => isMeagre_iff_countable_union_isNowhereDense.mp (hℱ_meagre M.1 M.2)
      let 𝒢 : Set (Set X) := ⋃ M : ℱ, S M
      have h𝒢_card : #𝒢 ≤ κ := by
        calc #𝒢 ≤ #ℱ * ⨆ M : ℱ, #↥(S M) := Cardinal.mk_iUnion_le _
          _ ≤ κ * ℵ₀ := by
              have hsup : (⨆ M : ℱ, #↥(S M)) ≤ ℵ₀ :=
                ciSup_le fun M => Cardinal.le_aleph0_iff_set_countable.mpr (hScount M)
              gcongr
          _ = κ := Cardinal.mul_eq_left hκ hκ Cardinal.aleph0_ne_zero
      have h𝒢_nwd : ∀ N ∈ 𝒢, IsNowhereDense N := by
        intro N hN
        obtain ⟨M, hNM⟩ := Set.mem_iUnion.mp hN
        exact hSnwd M N hNM
      have hsub : ⋃₀ ℱ ⊆ ⋃₀ 𝒢 := by
        intro x hx
        obtain ⟨M, hM, hxM⟩ := Set.mem_sUnion.mp hx
        obtain ⟨N, hNM, hxN⟩ := Set.mem_sUnion.mp (hSsub ⟨M, hM⟩ hxM)
        exact Set.mem_sUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨⟨M, hM⟩, hNM⟩, hxN⟩
      exact (dense_compl_sUnion_of_isNowhereDense_of_compact_t2 hCCC hMA h𝒢_card h𝒢_nwd).mono
        (Set.compl_subset_compl.mpr hsub)

/-! ### Regular Cuts and Stone Space Construction (Direction 2) -/

section StoneOfRegCuts

variable {P : Type u} [PartialOrder P]

/-- Orthogonal complement in a forcing poset: conditions incompatible with every element of `A`. -/
def forcingPerp (A : Set P) : Set P :=
  { p : P | ∀ a ∈ A, Incompatible p a }

lemma forcingPerp_antitone {A B : Set P} (h : A ⊆ B) :
    forcingPerp B ⊆ forcingPerp A :=
  fun _ hp a ha => hp a (h ha)

lemma subset_forcingPerp_forcingPerp (A : Set P) :
    A ⊆ forcingPerp (forcingPerp A) :=
  fun a ha _ hp => (hp a ha).symm

lemma forcingPerp_involutive (A : Set P) :
    forcingPerp (forcingPerp (forcingPerp A)) = forcingPerp A :=
  Set.Subset.antisymm
    (forcingPerp_antitone (subset_forcingPerp_forcingPerp A))
    (subset_forcingPerp_forcingPerp (forcingPerp A))

lemma forcingPerp_empty : forcingPerp (∅ : Set P) = Set.univ := by
  ext _; simp [forcingPerp]

lemma forcingPerp_univ : forcingPerp (Set.univ : Set P) = ∅ := by
  ext p
  simp only [forcingPerp, Set.mem_ofPred_eq, Set.mem_univ, forall_const, Set.mem_empty_iff_false,
    iff_false, not_forall]
  exact ⟨p, fun h => h (Compatible.refl p)⟩

lemma forcingPerp_downward {A : Set P} {p q : P}
    (hp : p ∈ forcingPerp A) (hqp : q ≤ p) : q ∈ forcingPerp A :=
  fun a ha => (hp a ha).mono_left hqp

lemma forcingPerp_union (A B : Set P) :
    forcingPerp (A ∪ B) = forcingPerp A ∩ forcingPerp B := by
  ext p
  simp only [forcingPerp, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun b hb => h b (Or.inr hb)⟩,
    fun ⟨hA, hB⟩ x hx => hx.elim (hA x) (hB x)⟩

lemma inter_eq_empty_iff_subset_forcingPerp {A B : Set P}
    (hA : ∀ p ∈ A, ∀ q ≤ p, q ∈ A) (hB : ∀ p ∈ B, ∀ q ≤ p, q ∈ B) :
    A ∩ B = ∅ ↔ A ⊆ forcingPerp B := by
  constructor
  · intro hempty a ha b hb ⟨r, hra, hrb⟩
    have hr : r ∈ A ∩ B := ⟨hA a ha r hra, hB b hb r hrb⟩
    rw [hempty] at hr
    exact hr
  · intro hsub
    rw [Set.eq_empty_iff_forall_notMem]
    intro p ⟨hpA, hpB⟩
    exact hsub hpA p hpB (Compatible.refl p)

/-- A **regular cut** in a forcing poset `P` is a subset `A ⊆ P` satisfying `A^⊥⊥ = A`. -/
@[ext]
structure RegCut (P : Type u) [PartialOrder P] where
  carrier : Set P
  regular : forcingPerp (forcingPerp carrier) = carrier

namespace RegCut

instance : PartialOrder (RegCut P) where
  le a b := a.carrier ⊆ b.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := RegCut.ext (Subset.antisymm h1 h2)

lemma downward (a : RegCut P) {p q : P} (hp : p ∈ a.carrier) (hqp : q ≤ p) :
    q ∈ a.carrier := by
  rw [← a.regular] at hp ⊢
  exact forcingPerp_downward hp hqp

/-- The bottom regular cut `∅`. -/
def bot : RegCut P :=
  ⟨∅, by rw [forcingPerp_empty, forcingPerp_univ]⟩

/-- The top regular cut `Set.univ`. -/
def top : RegCut P :=
  ⟨Set.univ, by rw [forcingPerp_univ, forcingPerp_empty]⟩

instance : OrderBot (RegCut P) where
  bot := bot
  bot_le _ := Set.empty_subset _

instance : OrderTop (RegCut P) where
  top := top
  le_top _ := Set.subset_univ _

/-- Meet of two regular cuts (set intersection). -/
def inf (a b : RegCut P) : RegCut P where
  carrier := a.carrier ∩ b.carrier
  regular := by
    apply Set.Subset.antisymm
    · intro p hp
      exact ⟨a.regular ▸ forcingPerp_antitone (forcingPerp_antitone Set.inter_subset_left) hp,
        b.regular ▸ forcingPerp_antitone (forcingPerp_antitone Set.inter_subset_right) hp⟩
    · exact subset_forcingPerp_forcingPerp _

/-- Complement of a regular cut (`a^⊥`). -/
def compl (a : RegCut P) : RegCut P where
  carrier := forcingPerp a.carrier
  regular := forcingPerp_involutive a.carrier

/-- Join of two regular cuts (`(a ∪ b)^⊥⊥`). -/
def sup (a b : RegCut P) : RegCut P where
  carrier := forcingPerp (forcingPerp (a.carrier ∪ b.carrier))
  regular := forcingPerp_involutive (forcingPerp (a.carrier ∪ b.carrier))

/-- Canonical dense embedding `p ↦ {p}^⊥⊥` of `P` into `RegCut P`. -/
def embed (p : P) : RegCut P where
  carrier := forcingPerp (forcingPerp {p})
  regular := forcingPerp_involutive (forcingPerp {p})

lemma mem_embed_self (p : P) : p ∈ (embed p).carrier :=
  subset_forcingPerp_forcingPerp {p} (Set.mem_singleton p)

lemma embed_ne_bot (p : P) : embed p ≠ ⊥ := by
  intro h
  have : p ∈ (⊥ : RegCut P).carrier := h ▸ mem_embed_self p
  exact this

lemma embed_mono {p q : P} (h : p ≤ q) : embed p ≤ embed q := by
  intro r hr
  have h1 : forcingPerp {q} ⊆ forcingPerp {p} := by
    intro x hx a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact (hx q (Set.mem_singleton q)).mono_right h
  exact forcingPerp_antitone h1 hr

lemma embed_le_of_mem {a : RegCut P} {p : P} (hp : p ∈ a.carrier) : embed p ≤ a := by
  have hsub : ({p} : Set P) ⊆ a.carrier := Set.singleton_subset_iff.mpr hp
  have := forcingPerp_antitone (forcingPerp_antitone hsub)
  change (embed p).carrier ⊆ a.carrier
  simpa only [embed, a.regular] using this

lemma inf_embed_eq_bot_iff {p q : P} : inf (embed p) (embed q) = ⊥ ↔ Incompatible p q := by
  constructor
  · intro h ⟨r, hrp, hrq⟩
    have hr : r ∈ (inf (embed p) (embed q)).carrier :=
      ⟨(embed p).downward (mem_embed_self p) hrp, (embed q).downward (mem_embed_self q) hrq⟩
    rw [h] at hr
    exact hr
  · intro hinc
    apply RegCut.ext
    change (embed p).carrier ∩ (embed q).carrier = ∅
    rw [inter_eq_empty_iff_subset_forcingPerp
      (fun _ hp _ hq => (embed p).downward hp hq)
      (fun _ hp _ hq => (embed q).downward hp hq)]
    intro r hr x hx
    have hq_sub : ({q} : Set P) ⊆ forcingPerp {p} := by
      intro y hy z hz
      rw [Set.mem_singleton_iff.mp hy, Set.mem_singleton_iff.mp hz]
      exact hinc.symm
    have hxq : x ∈ forcingPerp {p} := by
      have := forcingPerp_antitone (forcingPerp_antitone hq_sub) hx
      rwa [forcingPerp_involutive] at this
    exact hr x hxq

lemma le_sup_left (a b : RegCut P) : a ≤ sup a b :=
  Set.subset_union_left.trans (subset_forcingPerp_forcingPerp _)

lemma le_sup_right (a b : RegCut P) : b ≤ sup a b :=
  Set.subset_union_right.trans (subset_forcingPerp_forcingPerp _)

lemma sup_le {a b c : RegCut P} (ha : a ≤ c) (hb : b ≤ c) : sup a b ≤ c := by
  have hsub : a.carrier ∪ b.carrier ⊆ c.carrier := Set.union_subset ha hb
  have := forcingPerp_antitone (forcingPerp_antitone hsub)
  change (sup a b).carrier ⊆ c.carrier
  simpa only [sup, c.regular] using this

lemma inf_le_left (a b : RegCut P) : inf a b ≤ a := Set.inter_subset_left
lemma inf_le_right (a b : RegCut P) : inf a b ≤ b := Set.inter_subset_right

lemma le_inf {a b c : RegCut P} (ha : c ≤ a) (hb : c ≤ b) : c ≤ inf a b :=
  Set.subset_inter ha hb

lemma sup_compl_eq_top (a : RegCut P) : sup a (compl a) = ⊤ := by
  apply RegCut.ext
  change forcingPerp (forcingPerp (a.carrier ∪ forcingPerp a.carrier)) = Set.univ
  have hempty : forcingPerp (a.carrier ∪ forcingPerp a.carrier) = ∅ := by
    rw [forcingPerp_union, Set.eq_empty_iff_forall_notMem]
    intro p ⟨h1, h2⟩
    exact h2 p h1 (Compatible.refl p)
  rw [hempty, forcingPerp_empty]

lemma compl_le_of_sup_eq_top {a m : RegCut P} (h : sup m a = ⊤) : compl a ≤ m := by
  have hempty : forcingPerp m.carrier ∩ forcingPerp a.carrier = ∅ := by
    have h1 : forcingPerp (sup m a).carrier = ∅ := by
      rw [h]; exact forcingPerp_univ
    have h2 : forcingPerp (sup m a).carrier = forcingPerp (m.carrier ∪ a.carrier) :=
      forcingPerp_involutive _
    rw [h2, forcingPerp_union] at h1
    exact h1
  have hsub : forcingPerp a.carrier ⊆ forcingPerp (forcingPerp m.carrier) := by
    have hcomm : forcingPerp a.carrier ∩ forcingPerp m.carrier = ∅ := by
      rwa [Set.inter_comm]
    exact (inter_eq_empty_iff_subset_forcingPerp
      (fun _ hp _ hq => forcingPerp_downward hp hq)
      (fun _ hp _ hq => forcingPerp_downward hp hq)).mp hcomm
  change (compl a).carrier ⊆ m.carrier
  simpa only [compl, m.regular] using hsub

lemma compl_ne_top_of_ne_bot {a : RegCut P} (ha : a ≠ ⊥) : compl a ≠ ⊤ := by
  intro htop
  apply ha
  apply RegCut.ext
  have : forcingPerp a.carrier = Set.univ := congrArg RegCut.carrier htop
  rw [← a.regular, this, forcingPerp_univ]
  rfl

end RegCut

/-- The **Stone space of regular cuts** of `P`: Boolean homomorphisms `RegCut P → Bool`,
equipped with the subspace topology inherited from `RegCut P → Bool`. -/
abbrev StoneReg (P : Type u) [PartialOrder P] : Type u :=
  { u : RegCut P → Bool //
      u ⊥ = false ∧ u ⊤ = true ∧
      (∀ a b, u (RegCut.inf a b) = (u a && u b)) ∧
      (∀ a, u (RegCut.compl a) = !u a) }

namespace StoneReg

/-- The basic clopen set `[a]` in `StoneReg P`. -/
def clopen (a : RegCut P) : Set (StoneReg P) :=
  { u : StoneReg P | u.1 a = true }

lemma isClosed_stoneReg_set :
    IsClosed { u : RegCut P → Bool |
      u ⊥ = false ∧ u ⊤ = true ∧
      (∀ a b, u (RegCut.inf a b) = (u a && u b)) ∧
      (∀ a, u (RegCut.compl a) = !u a) } := by
  have h1 : IsClosed { u : RegCut P → Bool | u ⊥ = false } :=
    isClosed_eq (continuous_apply ⊥) continuous_const
  have h2 : IsClosed { u : RegCut P → Bool | u ⊤ = true } :=
    isClosed_eq (continuous_apply ⊤) continuous_const
  have h3 : IsClosed { u : RegCut P → Bool | ∀ a b, u (RegCut.inf a b) = (u a && u b) } := by
    have : { u : RegCut P → Bool | ∀ a b, u (RegCut.inf a b) = (u a && u b) } =
        ⋂ a : RegCut P, ⋂ b : RegCut P, { u | u (RegCut.inf a b) = (u a && u b) } := by
      ext u; simp
    rw [this]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    have hcont : Continuous (fun u : RegCut P → Bool => u a && u b) := by
      change Continuous ((fun xy : Bool × Bool => xy.1 && xy.2) ∘ fun u : RegCut P → Bool => (u a, u b))
      exact continuous_of_discreteTopology.comp ((continuous_apply a).prodMk (continuous_apply b))
    exact isClosed_eq (continuous_apply _) hcont
  have h4 : IsClosed { u : RegCut P → Bool | ∀ a, u (RegCut.compl a) = !u a } := by
    have : { u : RegCut P → Bool | ∀ a, u (RegCut.compl a) = !u a } =
        ⋂ a : RegCut P, { u | u (RegCut.compl a) = !u a } := by
      ext u; simp
    rw [this]
    refine isClosed_iInter fun a => ?_
    exact isClosed_eq (continuous_apply _)
      (continuous_of_discreteTopology.comp (continuous_apply a))
  exact h1.inter (h2.inter (h3.inter h4))

lemma compactSpace : CompactSpace (StoneReg P) :=
  isCompact_iff_compactSpace.mp isClosed_stoneReg_set.isCompact

lemma isOpen_clopen (a : RegCut P) : IsOpen (clopen a) := by
  have : clopen a = (fun u : StoneReg P => u.1 a) ⁻¹' {true} := by
    ext u; simp [clopen]
  rw [this]
  exact (isOpen_discrete {true}).preimage ((continuous_apply a).comp continuous_subtype_val)

lemma clopen_bot : clopen (⊥ : RegCut P) = ∅ := by
  ext u
  simp [clopen, u.2.1]

lemma clopen_inf (a b : RegCut P) : clopen (RegCut.inf a b) = clopen a ∩ clopen b := by
  ext u
  simp [clopen, u.2.2.2.1]

lemma clopen_compl (a : RegCut P) : clopen (RegCut.compl a) = (clopen a)ᶜ := by
  ext u
  simp [clopen, u.2.2.2.2]

lemma clopen_mono {a b : RegCut P} (h : a ≤ b) : clopen a ⊆ clopen b := by
  intro u hu
  have hinf : RegCut.inf a b = a := RegCut.ext (Set.inter_eq_left.mpr h)
  have h1 := u.2.2.2.1 a b
  rw [hinf, hu] at h1
  change u.1 b = true
  simpa using h1.symm

/-- Every nonzero regular cut determines a nonempty clopen set in `StoneReg P`, proved via
Mathlib's `Order.Ideal.IsProper.exists_le_maximal`. -/
lemma nonempty_clopen_of_ne_bot {a : RegCut P} (ha : a ≠ ⊥) : (clopen a).Nonempty := by
  classical
  have hprop : (Order.Ideal.principal (RegCut.compl a)).IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem, Order.Ideal.mem_principal]
    intro htop
    exact RegCut.compl_ne_top_of_ne_bot ha (le_antisymm le_top htop)
  obtain ⟨M, hle, hmax⟩ := hprop.exists_le_maximal
  have hM_proper : M.IsProper := hmax.1
  have hM_top : (⊤ : RegCut P) ∉ M := Order.Ideal.isProper_iff_top_notMem.mp hM_proper
  have hM_bot : (⊥ : RegCut P) ∈ M := by
    obtain ⟨m, hm⟩ := M.nonempty
    exact M.lower bot_le hm
  have hM_prime : ∀ x : RegCut P, x ∉ M → RegCut.compl x ∈ M := by
    intro x hxM
    let I_set : Set (RegCut P) := { y : RegCut P | ∃ m ∈ M, y ≤ RegCut.sup m x }
    have hI_ideal : Order.IsIdeal I_set := by
      refine ⟨?_, ?_, ?_⟩
      · rintro y₁ y₂ hle ⟨m, hm, hym⟩
        exact ⟨m, hm, hle.trans hym⟩
      · exact ⟨⊥, ⊥, hM_bot, bot_le⟩
      · rintro y₁ ⟨m₁, hm₁, hy₁⟩ y₂ ⟨m₂, hm₂, hy₂⟩
        obtain ⟨m, hm, hm₁m, hm₂m⟩ := M.directed m₁ hm₁ m₂ hm₂
        refine ⟨RegCut.sup m x, ⟨m, hm, le_rfl⟩, ?_, ?_⟩
        · exact hy₁.trans (RegCut.sup_le (hm₁m.trans (RegCut.le_sup_left m x))
            (RegCut.le_sup_right m x))
        · exact hy₂.trans (RegCut.sup_le (hm₂m.trans (RegCut.le_sup_left m x))
            (RegCut.le_sup_right m x))
    let I : Order.Ideal (RegCut P) := hI_ideal.toIdeal
    have hMI : M ≤ I := fun m hm => ⟨m, hm, RegCut.le_sup_left m x⟩
    have hxI : x ∈ I := ⟨⊥, hM_bot, RegCut.le_sup_right ⊥ x⟩
    have hne : M ≠ I := fun heq => hxM (heq ▸ hxI)
    have hlt : M < I := lt_of_le_of_ne hMI hne
    have hItop : (I : Set (RegCut P)) = Set.univ := hmax.2 hlt
    have htopI : (⊤ : RegCut P) ∈ I := by
      rw [← SetLike.mem_coe, hItop]
      exact Set.mem_univ _
    obtain ⟨m, hmM, htop_le⟩ := htopI
    have hsup_top : RegCut.sup m x = ⊤ := le_antisymm le_top htop_le
    exact M.lower (RegCut.compl_le_of_sup_eq_top hsup_top) hmM
  let u : RegCut P → Bool := fun x => decide (x ∉ M)
  have hu_bot : u ⊥ = false := by simp [u, hM_bot]
  have hu_top : u ⊤ = true := by simp [u, hM_top]
  have hu_compl : ∀ x, u (RegCut.compl x) = !u x := by
    intro x
    by_cases hx : x ∈ M
    · have hcnot : RegCut.compl x ∉ M := by
        intro hc
        obtain ⟨m, hm, hxm, hcm⟩ := M.directed x hx (RegCut.compl x) hc
        have htop_le : (⊤ : RegCut P) ≤ m :=
          (RegCut.sup_compl_eq_top x) ▸ RegCut.sup_le hxm hcm
        exact hM_top (M.lower htop_le hm)
      simp [u, hx, hcnot]
    · have hc : RegCut.compl x ∈ M := hM_prime x hx
      simp [u, hx, hc]
  have hu_inf : ∀ x y, u (RegCut.inf x y) = (u x && u y) := by
    intro x y
    by_cases hx : x ∈ M
    · have hxy : RegCut.inf x y ∈ M := M.lower (RegCut.inf_le_left x y) hx
      simp [u, hx, hxy]
    · by_cases hy : y ∈ M
      · have hxy : RegCut.inf x y ∈ M := M.lower (RegCut.inf_le_right x y) hy
        simp [u, hy, hxy]
      · have hxy : RegCut.inf x y ∉ M := by
          intro hmem
          have hcx : RegCut.compl x ∈ M := hM_prime x hx
          have hcy : RegCut.compl y ∈ M := hM_prime y hy
          obtain ⟨m₁, hm₁, hcx_m₁, hcy_m₁⟩ := M.directed _ hcx _ hcy
          obtain ⟨m₂, hm₂, hm₁_m₂, hxy_m₂⟩ := M.directed _ hm₁ _ hmem
          have hperp_empty : forcingPerp m₂.carrier = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro p hp
            have hpx : p ∈ x.carrier := by
              rw [← x.regular]
              intro q hq
              exact hp q (hm₁_m₂ (hcx_m₁ hq))
            have hpy : p ∈ y.carrier := by
              rw [← y.regular]
              intro q hq
              exact hp q (hm₁_m₂ (hcy_m₁ hq))
            have hpm : p ∈ m₂.carrier := hxy_m₂ ⟨hpx, hpy⟩
            exact hp p hpm (Compatible.refl p)
          have hm₂_top : m₂ = ⊤ := by
            apply RegCut.ext
            rw [← m₂.regular, hperp_empty, forcingPerp_empty]
            rfl
          exact hM_top (hm₂_top ▸ hm₂)
        simp [u, hx, hy, hxy]
  have ha_notM : a ∉ M := by
    intro haM
    have hca : RegCut.compl a ∈ M := hle (Order.Ideal.mem_principal.mpr le_rfl)
    obtain ⟨m, hm, ham, hcam⟩ := M.directed a haM (RegCut.compl a) hca
    have htop_le : (⊤ : RegCut P) ≤ m :=
      (RegCut.sup_compl_eq_top a) ▸ RegCut.sup_le ham hcam
    exact hM_top (M.lower htop_le hm)
  refine ⟨⟨u, hu_bot, hu_top, hu_inf, hu_compl⟩, ?_⟩
  change decide (a ∉ M) = true
  simp [ha_notM]

/-- Every nonempty open set in `StoneReg P` contains `clopen (RegCut.embed p)` for some `p : P`. -/
lemma exists_clopen_embed_subset {U : Set (StoneReg P)} (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∃ p : P, clopen (RegCut.embed p) ⊆ U := by
  classical
  obtain ⟨u, huU⟩ := hUne
  rw [isOpen_induced_iff] at hUopen
  obtain ⟨V, hVopen, rfl⟩ := hUopen
  rw [isOpen_pi_iff] at hVopen
  obtain ⟨I, t, ht_mem, ht_sub⟩ := hVopen u.1 huU
  have : Std.Commutative (RegCut.inf (P := P)) := ⟨fun x y => RegCut.ext (Set.inter_comm x.carrier y.carrier)⟩
  have : Std.Associative (RegCut.inf (P := P)) := ⟨fun x y z => RegCut.ext (Set.inter_assoc x.carrier y.carrier z.carrier)⟩
  let pick : RegCut P → RegCut P := fun a =>
    if u.1 a = true then a else RegCut.compl a
  let b : RegCut P := I.fold RegCut.inf ⊤ pick
  have hu_b : u.1 b = true := by
    have : ∀ (s : Finset (RegCut P)), u.1 (s.fold RegCut.inf ⊤ pick) = true := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using u.2.2.1
      | @insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rw [u.2.2.2.1, ih, Bool.and_true]
        simp only [pick]
        cases h : u.1 a <;> simp [u.2.2.2.2, h]
    exact this I
  have hb_ne : b ≠ ⊥ := by
    intro hbot
    rw [hbot, u.2.1] at hu_b
    cases hu_b
  have hb_ne_set : b.carrier.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hb_ne (RegCut.ext hempty)
  obtain ⟨p, hp⟩ := hb_ne_set
  refine ⟨p, ?_⟩
  intro v hv
  have hvb : v.1 b = true := clopen_mono (RegCut.embed_le_of_mem hp) hv
  have hv_all : ∀ a ∈ I, v.1 a = u.1 a := by
    have hfold : ∀ (s : Finset (RegCut P)), v.1 (s.fold RegCut.inf ⊤ pick) = true →
        ∀ a ∈ s, v.1 a = u.1 a := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _ h; exact False.elim (Finset.notMem_empty _ h)
      | @insert c s hc ih =>
        intro hval a ha
        rw [Finset.fold_insert hc, v.2.2.2.1] at hval
        have ⟨hvc, hvs⟩ := Bool.and_eq_true _ _ |>.mp hval
        rcases Finset.mem_insert.mp ha with rfl | has
        · simp only [pick] at hvc
          cases hu : u.1 a
          · simp only [hu, Bool.false_eq_true, ↓reduceIte, v.2.2.2.2, Bool.not_eq_true'] at hvc
            exact hvc
          · simp only [hu, ↓reduceIte] at hvc
            exact hvc
        · exact ih hvs a has
    exact hfold I hvb
  apply ht_sub
  intro a ha
  rw [hv_all a ha]
  exact (ht_mem a ha).2

/-- If `P` is ccc, then `StoneReg P` is a ccc topological space. -/
lemma isCCCTopSpace (hCCC : IsCCC P) : IsCCCTopSpace (StoneReg P) := by
  intro 𝒰 hopen hdisj
  choose f hf using fun U : 𝒰 => exists_clopen_embed_subset (hopen U.1 U.2).1 (hopen U.1 U.2).2
  have hrange_anti : IsForcingAntichain (Set.range f) := by
    rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩ hne hc
    have hUV : U.1 ≠ V.1 := fun h => hne (congrArg f (Subtype.ext h))
    have hinf_ne : RegCut.inf (RegCut.embed (f U)) (RegCut.embed (f V)) ≠ ⊥ :=
      fun heq => RegCut.inf_embed_eq_bot_iff.mp heq hc
    obtain ⟨w, hw⟩ := nonempty_clopen_of_ne_bot hinf_ne
    rw [clopen_inf] at hw
    exact Set.disjoint_left.mp (hdisj U.2 V.2 hUV) (hf U hw.1) (hf V hw.2)
  have hfinj : Function.Injective f := by
    intro U V heq
    by_contra hne
    have hUV : U.1 ≠ V.1 := fun h => hne (Subtype.ext h)
    obtain ⟨w, hw⟩ := nonempty_clopen_of_ne_bot (RegCut.embed_ne_bot (f U))
    exact Set.disjoint_left.mp (hdisj U.2 V.2 hUV) (hf U hw) (hf V (heq ▸ hw))
  have hcount : (Set.range f).Countable := hCCC _ hrange_anti
  have : Countable (Set.range f) := hcount.to_subtype
  have : Countable 𝒰 := Function.Injective.countable
    (f := fun U : 𝒰 => (⟨f U, ⟨U, rfl⟩⟩ : Set.range f))
    (fun U V h => hfinj (congrArg Subtype.val h))
  exact Set.countable_coe_iff.mp ‹Countable 𝒰›

lemma nonempty [Nonempty P] : Nonempty (StoneReg P) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨u, -⟩ := nonempty_clopen_of_ne_bot (RegCut.embed_ne_bot p)
  exact ⟨u⟩

end StoneReg

end StoneOfRegCuts

/-- **Topological / Baire-category characterization of Martin's Axiom** (Kunen Ch. II, Thm. 2.13;
Fremlin): `MA(κ)` holds iff no nonempty compact Hausdorff ccc topological space (in the same
universe) is a union of at most `κ` nowhere dense sets. -/
theorem martinAxiom_iff_compact_t2_ccc {κ : Cardinal.{u}} :
    MartinAxiom κ ↔
      ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X],
        IsCCCTopSpace X →
        ∀ ℱ : Set (Set X), #ℱ ≤ κ → (∀ N ∈ ℱ, IsNowhereDense N) → ⋃₀ ℱ ≠ Set.univ := by
  refine ⟨fun hMA X _ _ _ _ hCCC ℱ hℱ hnwd =>
    sUnion_ne_univ_of_isNowhereDense_of_compact_t2 hCCC hMA hℱ hnwd, fun hTop => ?_⟩
  by_cases hκ : ℵ₀ ≤ κ
  · refine (martinAxiom_iff_card_le hκ).mpr ?_
    intro P _ _ hPcard hPccc 𝒟 h𝒟card h𝒟dense
    let E : P × P → Set P := fun pq =>
      { r : P | (r ≤ pq.1 ∧ r ≤ pq.2) ∨ Incompatible r pq.1 ∨ Incompatible r pq.2 }
    have hE_dense : ∀ pq : P × P, IsDense (E pq) := by
      rintro ⟨p, q⟩ s
      by_cases hsp : Compatible s p
      · obtain ⟨t, hts, htp⟩ := hsp
        by_cases htq : Compatible t q
        · obtain ⟨r, hrt, hrq⟩ := htq
          exact ⟨r, Or.inl ⟨hrt.trans htp, hrq⟩, hrt.trans hts⟩
        · exact ⟨t, Or.inr (Or.inr htq), hts⟩
      · exact ⟨s, Or.inr (Or.inl hsp), le_rfl⟩
    let 𝒟' : Set (Set P) := insert Set.univ (𝒟 ∪ Set.range E)
    have h𝒟'_card : #𝒟' ≤ κ := by
      have hE_card : #(Set.range E) ≤ κ := by
        calc #(Set.range E) ≤ #(P × P) := Cardinal.mk_range_le
          _ = #P * #P := by simp [Cardinal.mk_prod]
          _ ≤ κ * κ := by gcongr
          _ = κ := Cardinal.mul_eq_self hκ
      have hunion : #↥(𝒟 ∪ Set.range E) ≤ κ := by
        calc #↥(𝒟 ∪ Set.range E) ≤ #𝒟 + #(Set.range E) := Cardinal.mk_union_le _ _
          _ ≤ κ + κ := add_le_add h𝒟card hE_card
          _ = κ := Cardinal.add_eq_self hκ
      calc #𝒟' ≤ #↥(𝒟 ∪ Set.range E) + 1 := Cardinal.mk_insert_le
        _ ≤ κ + 1 := add_le_add hunion le_rfl
        _ = κ := Cardinal.add_one_eq hκ
    have h𝒟'_dense : ∀ D ∈ 𝒟', IsDense D := by
      rintro D (rfl | hD | ⟨pq, rfl⟩)
      · exact fun p => ⟨p, Set.mem_univ p, le_rfl⟩
      · exact h𝒟dense D hD
      · exact hE_dense pq
    have : CompactSpace (StoneReg P) := StoneReg.compactSpace
    have : Nonempty (StoneReg P) := StoneReg.nonempty
    have hStoneCCC : IsCCCTopSpace (StoneReg P) := StoneReg.isCCCTopSpace hPccc
    let openOf : Set P → Set (StoneReg P) := fun D =>
      ⋃ p ∈ D, StoneReg.clopen (RegCut.embed p)
    let nwdOf : Set P → Set (StoneReg P) := fun D => (openOf D)ᶜ
    have hnwd : ∀ D ∈ 𝒟', IsNowhereDense (nwdOf D) := by
      intro D hD
      refine (isClosed_compl_and_isNowhereDense_compl.mpr ⟨?_, ?_⟩).2
      · exact isOpen_biUnion fun p _ => StoneReg.isOpen_clopen (RegCut.embed p)
      · rw [dense_iff_inter_open]
        intro U hUopen hUne
        obtain ⟨p, hpU⟩ := StoneReg.exists_clopen_embed_subset hUopen hUne
        obtain ⟨q, hqD, hqp⟩ := h𝒟'_dense D hD p
        obtain ⟨w, hw⟩ := StoneReg.nonempty_clopen_of_ne_bot (RegCut.embed_ne_bot q)
        exact ⟨w, hpU (StoneReg.clopen_mono (RegCut.embed_mono hqp) hw),
          Set.mem_biUnion hqD hw⟩
    let ℱ : Set (Set (StoneReg P)) := nwdOf '' 𝒟'
    have hℱ_card : #ℱ ≤ κ := (Cardinal.mk_image_le).trans h𝒟'_card
    have hℱ_nwd : ∀ N ∈ ℱ, IsNowhereDense N := by
      rintro _ ⟨D, hD, rfl⟩
      exact hnwd D hD
    have hne_univ : ⋃₀ ℱ ≠ Set.univ := hTop hStoneCCC ℱ hℱ_card hℱ_nwd
    have hex_u : ∃ u : StoneReg P, u ∉ ⋃₀ ℱ := by
      by_contra hall
      push Not at hall
      exact hne_univ (Set.eq_univ_of_forall hall)
    obtain ⟨u, hu⟩ := hex_u
    have hu_open : ∀ D ∈ 𝒟', u ∈ openOf D := by
      intro D hD
      by_contra hnot
      exact hu (Set.mem_sUnion.mpr ⟨nwdOf D, ⟨D, hD, rfl⟩, hnot⟩)
    let S : Set P := { p : P | u.1 (RegCut.embed p) = true }
    have hS_pfilter : Order.IsPFilter S := by
      refine Order.IsPFilter.of_def ?_ ?_ ?_
      · obtain ⟨p, -, hp⟩ := Set.mem_iUnion₂.mp (hu_open Set.univ (Set.mem_insert _ _))
        exact ⟨p, hp⟩
      · intro p hp q hq
        obtain ⟨r, hrE, hru⟩ :=
          Set.mem_iUnion₂.mp (hu_open (E (p, q)) (Set.mem_insert_of_mem _ (Or.inr ⟨(p, q), rfl⟩)))
        have hcompat : ∀ a ∈ S, ∀ b ∈ S, Compatible a b := by
          intro a ha b hb
          have hinf_true : u.1 (RegCut.inf (RegCut.embed a) (RegCut.embed b)) = true := by
            rw [u.2.2.2.1, ha, hb]; rfl
          have hinf_ne : RegCut.inf (RegCut.embed a) (RegCut.embed b) ≠ ⊥ := by
            intro hbot
            rw [hbot, u.2.1] at hinf_true
            cases hinf_true
          by_contra hinc
          exact hinf_ne (RegCut.inf_embed_eq_bot_iff.mpr hinc)
        rcases hrE with ⟨hrp, hrq⟩ | hincp | hincq
        · exact ⟨r, hru, hrp, hrq⟩
        · exact False.elim (hincp (hcompat r hru p hp))
        · exact False.elim (hincq (hcompat r hru q hq))
      · intro x y hxy hx
        exact StoneReg.clopen_mono (RegCut.embed_mono hxy) hx
    refine ⟨hS_pfilter.toPFilter, ?_⟩
    intro D hD
    obtain ⟨p, hpD, hpu⟩ :=
      Set.mem_iUnion₂.mp (hu_open D (Set.mem_insert_of_mem _ (Or.inl hD)))
    exact ⟨p, hpu, hpD⟩
  · exact martinAxiom_of_le_aleph0 (le_of_not_ge hκ)

/-! ### Baire Category Consequence of `MA(κ)` in Second-Countable Spaces -/

/-- Auxiliary σ-centered forcing poset used to cover a family `ℱ` of nowhere dense sets by a
countable union of closed nowhere dense sets in a second-countable space. -/
private structure MeagreForcing {X : Type u} [TopologicalSpace X]
    (b : ℕ → Set X) (ℱ : Set (Set X)) where
  opens : Finset (ℕ × ℕ)
  avoids : Finset (ℕ × ℱ)
  disjoint_cond : ∀ nk ∈ opens, ∀ nN ∈ avoids, nk.1 = nN.1 → Disjoint (b nk.2) (closure nN.2.1)

private def MeagreForcing.le {X : Type u} [TopologicalSpace X] {b : ℕ → Set X} {ℱ : Set (Set X)}
    (q p : MeagreForcing b ℱ) : Prop :=
  p.opens ⊆ q.opens ∧ p.avoids ⊆ q.avoids

private local instance instPartialOrderMeagreForcing {X : Type u} [TopologicalSpace X]
    {b : ℕ → Set X} {ℱ : Set (Set X)} : PartialOrder (MeagreForcing b ℱ) where
  le := MeagreForcing.le
  le_refl _ := ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h1 h2 := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  le_antisymm p q h1 h2 := by
    cases p; cases q
    simp only [MeagreForcing.le] at h1 h2
    congr 1
    · exact Finset.Subset.antisymm h2.1 h1.1
    · exact Finset.Subset.antisymm h2.2 h1.2

private lemma isSigmaCentered_meagreForcing {X : Type u} [TopologicalSpace X]
    (b : ℕ → Set X) (ℱ : Set (Set X)) :
    IsSigmaCentered (MeagreForcing b ℱ) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset (ℕ × ℕ))
  refine ⟨fun n => { p : MeagreForcing b ℱ | p.opens = e n }, ?_, ?_⟩
  · ext p
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := he p.opens
    exact ⟨n, hn.symm⟩
  · intro n F hF
    refine ⟨⟨e n, F.biUnion MeagreForcing.avoids, ?_⟩, ?_⟩
    · intro nk hnk nN hnN heq
      obtain ⟨p, hpF, hnNp⟩ := Finset.mem_biUnion.mp hnN
      have hpo : p.opens = e n := hF hpF
      exact p.disjoint_cond nk (hpo.symm ▸ hnk) nN hnNp heq
    · intro p hpF
      have hpo : p.opens = e n := hF hpF
      exact ⟨by rw [hpo], Finset.subset_biUnion_of_mem MeagreForcing.avoids hpF⟩

/-- Under `MA(κ)`, any union of `≤ κ` nowhere dense sets in a second-countable topological space
is meagre (Kunen Ch. II, Thm. 2.21). -/
theorem isMeagre_sUnion_of_isNowhereDense_of_secondCountable {X : Type u}
    [TopologicalSpace X] [SecondCountableTopology X]
    {κ : Cardinal.{u}} (hMA : MartinAxiom κ)
    {ℱ : Set (Set X)} (hℱ_card : #ℱ ≤ κ) (hℱ_nwd : ∀ N ∈ ℱ, IsNowhereDense N) :
    IsMeagre (⋃₀ ℱ) := by
  classical
  by_cases hκ : κ < ℵ₀
  · have hℱ_count : ℱ.Countable :=
      Cardinal.le_aleph0_iff_set_countable.mp (hℱ_card.trans (le_of_lt hκ))
    rw [Set.sUnion_eq_biUnion]
    exact isMeagre_biUnion hℱ_count fun N hN => (hℱ_nwd N hN).isMeagre
  · push Not at hκ
    by_cases hX : IsEmpty X
    · have : ⋃₀ ℱ = ∅ := Set.eq_empty_of_isEmpty _
      rw [this]
      exact IsMeagre.empty
    · rw [not_isEmpty_iff] at hX
      obtain ⟨ℬ, hℬcount, -, hℬbasis⟩ := TopologicalSpace.exists_countable_basis X
      let ℬ₀ : Set (Set X) := { B ∈ ℬ | B.Nonempty }
      have hℬ₀_ne : ℬ₀.Nonempty := by
        obtain ⟨x⟩ := hX
        obtain ⟨B, hBℬ, hxB, -⟩ := hℬbasis.mem_nhds_iff.mp (isOpen_univ.mem_nhds (Set.mem_univ x))
        exact ⟨B, hBℬ, ⟨x, hxB⟩⟩
      have hℬ₀_count : ℬ₀.Countable := hℬcount.mono (fun _ h => h.1)
      have : Nonempty ℬ₀ := hℬ₀_ne.to_subtype
      have : Countable ℬ₀ := hℬ₀_count.to_subtype
      obtain ⟨b₀, hb₀_surj⟩ := exists_surjective_nat ℬ₀
      let b : ℕ → Set X := fun n => (b₀ n).1
      have hb_open : ∀ n, IsOpen (b n) := fun n => hℬbasis.isOpen (b₀ n).2.1
      have hb_ne : ∀ n, (b n).Nonempty := fun n => (b₀ n).2.2
      have hb_basis : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ k : ℕ, b k ⊆ U := by
        intro U hUopen ⟨x, hxU⟩
        obtain ⟨B, hBℬ, hxB, hBU⟩ := hℬbasis.mem_nhds_iff.mp (hUopen.mem_nhds hxU)
        obtain ⟨k, hk⟩ := hb₀_surj ⟨B, hBℬ, ⟨x, hxB⟩⟩
        exact ⟨k, by simpa [b, hk] using hBU⟩
      have : Nonempty (MeagreForcing b ℱ) :=
        ⟨⟨∅, ∅, fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩
      have hCCC : IsCCC (MeagreForcing b ℱ) := (isSigmaCentered_meagreForcing b ℱ).isCCC
      let D : ℕ × ℕ → Set (MeagreForcing b ℱ) := fun nm =>
        { p | ∃ k : ℕ, (nm.1, k) ∈ p.opens ∧ (b k ∩ b nm.2).Nonempty }
      let E : ℱ → Set (MeagreForcing b ℱ) := fun N =>
        { p | ∃ n : ℕ, (n, N) ∈ p.avoids }
      let 𝒟 : Set (Set (MeagreForcing b ℱ)) := Set.range D ∪ Set.range E
      have h𝒟_card : #𝒟 ≤ κ := by
        have hD_card : #(Set.range D) ≤ κ := by
          have h1 : #(Set.range D) ≤ ℵ₀ :=
            Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range D)
          exact h1.trans hκ
        have hE_card : #(Set.range E) ≤ κ := Cardinal.mk_range_le.trans hℱ_card
        calc #𝒟 ≤ #(Set.range D) + #(Set.range E) := Cardinal.mk_union_le _ _
          _ ≤ κ + κ := add_le_add hD_card hE_card
          _ = κ := Cardinal.add_eq_self hκ
      have h𝒟_dense : ∀ S ∈ 𝒟, IsDense S := by
        rintro S (⟨⟨n, m⟩, rfl⟩ | ⟨N, rfl⟩) p
        · let bad : Finset (ℕ × ℱ) := p.avoids.filter (fun x => x.1 = n)
          let K : Set X := ⋃ x ∈ bad, closure x.2.1
          have hK_nwd : IsNowhereDense K :=
            IsNowhereDense.biUnion fun x _ => (hℱ_nwd x.2.1 x.2.2).closure
          have hK_closed : IsClosed K :=
            bad.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
          have hdiff_ne : (b m \ K).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
            have hsub_int : b m ⊆ interior (closure K) :=
              interior_maximal (hempty.trans subset_closure) (hb_open m)
            rw [hK_nwd] at hsub_int
            obtain ⟨x, hx⟩ := hb_ne m
            exact hsub_int hx
          obtain ⟨k, hksub⟩ := hb_basis (b m \ K) ((hb_open m).sdiff hK_closed) hdiff_ne
          refine ⟨⟨insert (n, k) p.opens, p.avoids, ?_⟩, ?_, Finset.subset_insert _ _, Finset.Subset.refl _⟩
          · intro nk hnk nN hnN heq
            rcases Finset.mem_insert.mp hnk with rfl | hnk_old
            · have hnN_bad : nN ∈ bad := Finset.mem_filter.mpr ⟨hnN, heq.symm⟩
              rw [Set.disjoint_left]
              intro x hxk hxcl
              exact (hksub hxk).2 (Set.mem_biUnion hnN_bad hxcl)
            · exact p.disjoint_cond nk hnk_old nN hnN heq
          · refine ⟨k, Finset.mem_insert_self _ _, ?_⟩
            obtain ⟨x, hxk⟩ := hb_ne k
            exact ⟨x, hxk, (hksub hxk).1⟩
        · obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (p.opens.image Prod.fst)
          refine ⟨⟨p.opens, insert (n, N) p.avoids, ?_⟩, ?_, Finset.Subset.refl _, Finset.subset_insert _ _⟩
          · intro nk hnk nN hnN heq
            rcases Finset.mem_insert.mp hnN with rfl | hnN_old
            · exfalso
              exact hn (Finset.mem_image.mpr ⟨nk, hnk, heq⟩)
            · exact p.disjoint_cond nk hnk nN hnN_old heq
          · exact ⟨n, Finset.mem_insert_self _ _⟩
      obtain ⟨G, hG⟩ := hMA hCCC 𝒟 h𝒟_card h𝒟_dense
      let W : ℕ → Set X := fun n => ⋃ (p ∈ G) (k : ℕ) (_ : (n, k) ∈ p.opens), b k
      have hW_open : ∀ n, IsOpen (W n) := fun n =>
        isOpen_biUnion fun _ _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => hb_open _
      have hW_dense : ∀ n, Dense (W n) := by
        intro n
        rw [dense_iff_inter_open]
        intro U hUopen hUne
        obtain ⟨m, hm⟩ := hb_basis U hUopen hUne
        obtain ⟨p, hpG, k, hnk, x, hxk, hxm⟩ := hG (D (n, m)) (Or.inl ⟨(n, m), rfl⟩)
        exact ⟨x, hm hxm, Set.mem_biUnion hpG (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hnk, hxk⟩⟩)⟩
      have hcover : ⋃₀ ℱ ⊆ ⋃ n : ℕ, (W n)ᶜ := by
        intro x hx
        obtain ⟨N, hN, hxN⟩ := Set.mem_sUnion.mp hx
        obtain ⟨p₀, hp₀G, n, hnN⟩ := hG (E ⟨N, hN⟩) (Or.inr ⟨⟨N, hN⟩, rfl⟩)
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        intro hxW
        simp only [W, Set.mem_iUnion] at hxW
        obtain ⟨p₁, hp₁G, k, hnk, hxk⟩ := hxW
        obtain ⟨p₂, -, hp₂₀, hp₂₁⟩ := G.directed p₀ hp₀G p₁ hp₁G
        have hdisj := p₂.disjoint_cond (n, k) (hp₂₁.1 hnk) (n, ⟨N, hN⟩) (hp₂₀.2 hnN) rfl
        exact Set.disjoint_left.mp hdisj hxk (subset_closure hxN)
      refine (isMeagre_iUnion fun n => ?_).mono hcover
      exact (isClosed_compl_and_isNowhereDense_compl.mpr ⟨hW_open n, hW_dense n⟩).2.isMeagre

/-- **Baire category consequence of `MA(κ)`** (Kunen Ch. II, Thm. 2.21): in any second-countable
topological space, any union of `≤ κ` meagre sets is meagre. -/
theorem isMeagre_sUnion_of_secondCountable {X : Type u}
    [TopologicalSpace X] [SecondCountableTopology X]
    {κ : Cardinal.{u}} (hMA : MartinAxiom κ)
    {ℱ : Set (Set X)} (hℱ_card : #ℱ ≤ κ) (hℱ_meagre : ∀ M ∈ ℱ, IsMeagre M) :
    IsMeagre (⋃₀ ℱ) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱne
  · simp [IsMeagre.empty]
  · by_cases hκ : κ < ℵ₀
    · have hℱ_count : ℱ.Countable :=
        Cardinal.le_aleph0_iff_set_countable.mp (hℱ_card.trans (le_of_lt hκ))
      rw [Set.sUnion_eq_biUnion]
      exact isMeagre_biUnion hℱ_count hℱ_meagre
    · push Not at hκ
      have : Nonempty ℱ := hℱne.to_subtype
      choose S hSnwd hScount hSsub using
        fun M : ℱ => isMeagre_iff_countable_union_isNowhereDense.mp (hℱ_meagre M.1 M.2)
      let 𝒢 : Set (Set X) := ⋃ M : ℱ, S M
      have h𝒢_card : #𝒢 ≤ κ := by
        calc #𝒢 ≤ #ℱ * ⨆ M : ℱ, #↥(S M) := Cardinal.mk_iUnion_le _
          _ ≤ κ * ℵ₀ := by
              have hsup : (⨆ M : ℱ, #↥(S M)) ≤ ℵ₀ :=
                ciSup_le fun M => Cardinal.le_aleph0_iff_set_countable.mpr (hScount M)
              gcongr
          _ = κ := Cardinal.mul_eq_left hκ hκ Cardinal.aleph0_ne_zero
      have h𝒢_nwd : ∀ N ∈ 𝒢, IsNowhereDense N := by
        intro N hN
        obtain ⟨M, hNM⟩ := Set.mem_iUnion.mp hN
        exact hSnwd M N hNM
      have hsub : ⋃₀ ℱ ⊆ ⋃₀ 𝒢 := by
        intro x hx
        obtain ⟨M, hM, hxM⟩ := Set.mem_sUnion.mp hx
        obtain ⟨N, hNM, hxN⟩ := Set.mem_sUnion.mp (hSsub ⟨M, hM⟩ hxM)
        exact Set.mem_sUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨⟨M, hM⟩, hNM⟩, hxN⟩
      exact (isMeagre_sUnion_of_isNowhereDense_of_secondCountable hMA h𝒢_card h𝒢_nwd).mono hsub

/-- In any second-countable Baire space (including Polish spaces and second-countable compact
Hausdorff spaces), under `MA(κ)` the complement of any union of `≤ κ` meagre sets is dense. -/
theorem dense_compl_sUnion_of_isMeagre_of_baire {X : Type u}
    [TopologicalSpace X] [SecondCountableTopology X] [BaireSpace X]
    {κ : Cardinal.{u}} (hMA : MartinAxiom κ)
    {ℱ : Set (Set X)} (hℱ_card : #ℱ ≤ κ) (hℱ_meagre : ∀ M ∈ ℱ, IsMeagre M) :
    Dense (⋃₀ ℱ)ᶜ :=
  dense_of_mem_residual (isMeagre_sUnion_of_secondCountable hMA hℱ_card hℱ_meagre)

/-! ### Measure-Zero Unions under `MA(κ)` (Kunen Ch. II, Thm. 2.22) -/

/-- The forcing poset of open sets of measure strictly less than `ε`, ordered by reverse inclusion
(`V ≤ U ↔ U ⊆ V`, i.e., `OrderDual` of inclusion on `{ U : Set X // IsOpen U ∧ μ U < ε }`). -/
abbrev OpenMeasureLT {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (ε : ℝ≥0∞) :=
  OrderDual { U : Set X // IsOpen U ∧ μ U < ε }

/-- The forcing poset `OpenMeasureLT μ ε` satisfies the countable chain condition whenever `X`
is second-countable and `μ` is Borel (`OpensMeasurableSpace`) (Kunen Ch. II,
Lemma 2.22). -/
theorem isCCC_openMeasureLT {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (ε : ℝ≥0∞) :
    IsCCC (OpenMeasureLT μ ε) := by
  classical
  intro A hA
  by_contra hAunc
  have hex_n : ∀ U : A, ∃ n : ℕ, μ (OrderDual.ofDual U.1).1 + (n : ℝ≥0∞)⁻¹ < ε := by
    intro U
    have hlt : μ (OrderDual.ofDual U.1).1 < ε := (OrderDual.ofDual U.1).2.2
    have hdiff_pos : 0 < ε - μ (OrderDual.ofDual U.1).1 := tsub_pos_iff_lt.mpr hlt
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hdiff_pos.ne'
    have hfin : μ (OrderDual.ofDual U.1).1 ≠ ⊤ := (hlt.trans_le le_top).ne
    refine ⟨n, ?_⟩
    calc μ (OrderDual.ofDual U.1).1 + (n : ℝ≥0∞)⁻¹
        < μ (OrderDual.ofDual U.1).1 + (ε - μ (OrderDual.ofDual U.1).1) :=
          ENNReal.add_lt_add_left hfin hn
      _ = ε := add_tsub_cancel_of_le (le_of_lt hlt)
  let slice : ℕ → Set (OpenMeasureLT μ ε) := fun n =>
    { U ∈ A | μ (OrderDual.ofDual U).1 + (n : ℝ≥0∞)⁻¹ < ε }
  have hA_cov : A ⊆ ⋃ n : ℕ, slice n := by
    intro U hU
    obtain ⟨n, hn⟩ := hex_n ⟨U, hU⟩
    exact Set.mem_iUnion.mpr ⟨n, hU, hn⟩
  have hex_slice : ∃ n : ℕ, ¬ (slice n).Countable := by
    by_contra hall
    push Not at hall
    exact hAunc ((Set.countable_iUnion hall).mono hA_cov)
  obtain ⟨n, hn_unc⟩ := hex_slice
  let δ : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹
  have hδ_pos : 0 < δ := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
  obtain ⟨ℬ, hℬcount, -, hℬbasis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable ℬ := hℬcount.to_subtype
  have hfin_approx : ∀ U ∈ slice n, ∃ F : Finset ℬ,
      (⋃ V ∈ F, (V : Set X)) ⊆ (OrderDual.ofDual U).1 ∧
      μ ((OrderDual.ofDual U).1 \ (⋃ V ∈ F, (V : Set X))) ≤ δ := by
    intro U hU
    let Uset : Set X := (OrderDual.ofDual U).1
    have hUopen : IsOpen Uset := (OrderDual.ofDual U).2.1
    have hUfin : μ Uset ≠ ⊤ := ((OrderDual.ofDual U).2.2.trans_le le_top).ne
    by_cases hBempty : ℬ = ∅
    · refine ⟨∅, by simp, ?_⟩
      have hUempty : Uset = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨V, hVℬ, -, -⟩ := hℬbasis.mem_nhds_iff.mp (hUopen.mem_nhds hx)
        rw [hBempty] at hVℬ
        exact hVℬ
      have : (OrderDual.ofDual U).1 \ (⋃ V ∈ (∅ : Finset ℬ), (V : Set X)) = ∅ := by
        change Uset \ _ = ∅
        simp [hUempty]
      rw [this, measure_empty]
      exact zero_le
    · have hBne : ℬ.Nonempty := Set.nonempty_iff_ne_empty.mpr hBempty
      have : Nonempty ℬ := hBne.to_subtype
      obtain ⟨e, he_surj⟩ := exists_surjective_nat ℬ
      let seqF : ℕ → Finset ℬ := fun m =>
        (Finset.range m).image e |>.filter (fun V => (V : Set X) ⊆ Uset)
      let seqS : ℕ → Set X := fun m => ⋃ V ∈ seqF m, (V : Set X)
      have hseq_sub : ∀ m, seqS m ⊆ Uset := by
        intro m x hx
        simp only [seqS, Set.mem_iUnion] at hx
        obtain ⟨V, hVF, hxV⟩ := hx
        exact (Finset.mem_filter.mp hVF).2 hxV
      have hseq_mono : Monotone seqS := by
        intro m₁ m₂ hm x hx
        simp only [seqS, Set.mem_iUnion] at hx ⊢
        obtain ⟨V, hVF, hxV⟩ := hx
        obtain ⟨himg, hsub⟩ := Finset.mem_filter.mp hVF
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp himg
        exact ⟨e k, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hm), rfl⟩,
            hsub⟩, hxV⟩
      have hseq_union : (⋃ m, seqS m) = Uset := by
        apply Set.Subset.antisymm (Set.iUnion_subset hseq_sub)
        intro x hx
        obtain ⟨V, hVℬ, hxV, hVU⟩ := hℬbasis.mem_nhds_iff.mp (hUopen.mem_nhds hx)
        obtain ⟨k, hk⟩ := he_surj ⟨V, hVℬ⟩
        refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
        simp only [seqS, Set.mem_iUnion]
        refine ⟨⟨V, hVℬ⟩, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hk⟩, hVU⟩, hxV⟩
      have htend : Filter.Tendsto (fun m => μ (seqS m)) Filter.atTop (𝓝 (μ Uset)) := by
        rw [← hseq_union]
        exact tendsto_measure_iUnion_atTop hseq_mono
      by_cases hUle : μ Uset ≤ δ
      · exact ⟨∅, by simp, by simpa using hUle⟩
      · push Not at hUle
        have hlt : μ Uset - δ < μ Uset :=
          ENNReal.sub_lt_self hUfin (ne_of_gt (hδ_pos.trans hUle)) hδ_pos.ne'
        have hev : ∀ᶠ m in Filter.atTop, μ Uset - δ < μ (seqS m) :=
          htend.eventually (Ioi_mem_nhds hlt)
        obtain ⟨m, hm⟩ := hev.exists
        refine ⟨seqF m, hseq_sub m, ?_⟩
        have hmeas : MeasurableSet (seqS m) :=
          (isOpen_biUnion fun V (_ : V ∈ seqF m) => hℬbasis.isOpen V.2).measurableSet
        have hfin_seq : μ (seqS m) ≠ ⊤ :=
          ((measure_mono (hseq_sub m)).trans_lt (OrderDual.ofDual U).2.2 |>.trans_le le_top).ne
        rw [measure_sdiff (hseq_sub m) hmeas.nullMeasurableSet hfin_seq]
        exact tsub_le_iff_left.mpr (by
          have := le_of_lt hm
          rw [tsub_le_iff_left] at this
          rwa [add_comm])
  choose F hFsub hFdiff using fun U : slice n => hfin_approx U.1 U.2
  have hex_pair : ∃ U₁ : slice n, ∃ U₂ : slice n, U₁ ≠ U₂ ∧ F U₁ = F U₂ := by
    by_contra hall
    push Not at hall
    have hFinj : Function.Injective F := by
      intro U₁ U₂ heq
      by_contra hne
      exact hall U₁ U₂ hne heq
    have : Countable (slice n) := hFinj.countable
    exact hn_unc (Set.countable_coe_iff.mp ‹Countable (slice n)›)
  obtain ⟨U₁, U₂, hne, hFeq⟩ := hex_pair
  have hne' : U₁.1 ≠ U₂.1 := fun h => hne (Subtype.ext h)
  let Wset : Set X := (OrderDual.ofDual U₁.1).1 ∪ (OrderDual.ofDual U₂.1).1
  have hWopen : IsOpen Wset := (OrderDual.ofDual U₁.1).2.1.union (OrderDual.ofDual U₂.1).2.1
  have hWsub : Wset ⊆ (OrderDual.ofDual U₁.1).1 ∪
      ((OrderDual.ofDual U₂.1).1 \ (⋃ V ∈ F U₂, (V : Set X))) := by
    intro x hx
    rcases hx with hx₁ | hx₂
    · exact Or.inl hx₁
    · by_cases hxF : x ∈ ⋃ V ∈ F U₂, (V : Set X)
      · exact Or.inl (hFsub U₁ (hFeq ▸ hxF))
      · exact Or.inr ⟨hx₂, hxF⟩
  have hWmeas : μ Wset < ε := by
    calc μ Wset
        ≤ μ ((OrderDual.ofDual U₁.1).1 ∪
            ((OrderDual.ofDual U₂.1).1 \ (⋃ V ∈ F U₂, (V : Set X)))) := measure_mono hWsub
      _ ≤ μ (OrderDual.ofDual U₁.1).1 +
            μ ((OrderDual.ofDual U₂.1).1 \ (⋃ V ∈ F U₂, (V : Set X))) := measure_union_le _ _
      _ ≤ μ (OrderDual.ofDual U₁.1).1 + δ := add_le_add_right (hFdiff U₂) _
      _ < ε := U₁.2.2
  let W : OpenMeasureLT μ ε := OrderDual.toDual ⟨Wset, hWopen, hWmeas⟩
  exact hA U₁.2.1 U₂.2.1 hne' ⟨W, Set.subset_union_left, Set.subset_union_right⟩

/-- **Measure-zero union consequence of `MA(κ)`** (Kunen Ch. II, Thm. 2.22, general form):
for any outer-regular Borel measure `μ` on a second-countable topological space `X`, under `MA(κ)`
every union of `≤ κ` sets of `μ`-measure `0` has `μ`-measure `0`. -/
theorem measure_sUnion_eq_zero_of_outerRegular {X : Type u}
    [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.OuterRegular]
    {κ : Cardinal.{u}} (hMA : MartinAxiom κ)
    {𝒜 : Set (Set X)} (h𝒜_card : #𝒜 ≤ κ) (h𝒜_null : ∀ A ∈ 𝒜, μ A = 0) :
    μ (⋃₀ 𝒜) = 0 := by
  classical
  have hle_eps : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ → μ (⋃₀ 𝒜) ≤ ε := by
    intro ε hε_pos hε_top
    have hCCC : IsCCC (OpenMeasureLT μ ε) := isCCC_openMeasureLT μ ε
    have : Nonempty (OpenMeasureLT μ ε) :=
      ⟨OrderDual.toDual ⟨∅, isOpen_empty, by simpa using hε_pos⟩⟩
    let D : Set X → Set (OpenMeasureLT μ ε) := fun A =>
      { U | A ⊆ (OrderDual.ofDual U).1 }
    let 𝒟 : Set (Set (OpenMeasureLT μ ε)) := D '' 𝒜
    have h𝒟_card : #𝒟 ≤ κ := (Cardinal.mk_image_le).trans h𝒜_card
    have h𝒟_dense : ∀ E ∈ 𝒟, IsDense E := by
      rintro _ ⟨A, hA, rfl⟩ U
      have hU_lt : μ (OrderDual.ofDual U).1 < ε := (OrderDual.ofDual U).2.2
      have hU_fin : μ (OrderDual.ofDual U).1 ≠ ⊤ := (hU_lt.trans_le le_top).ne
      have hdiff_pos : 0 < ε - μ (OrderDual.ofDual U).1 := tsub_pos_iff_lt.mpr hU_lt
      have hA_lt : μ A < ε - μ (OrderDual.ofDual U).1 := by
        rw [h𝒜_null A hA]; exact hdiff_pos
      obtain ⟨V, hAV, hVopen, hVlt⟩ := A.exists_isOpen_lt_of_lt _ hA_lt
      have hUV_lt : μ ((OrderDual.ofDual U).1 ∪ V) < ε := by
        calc μ ((OrderDual.ofDual U).1 ∪ V)
            ≤ μ (OrderDual.ofDual U).1 + μ V := measure_union_le _ _
          _ < μ (OrderDual.ofDual U).1 + (ε - μ (OrderDual.ofDual U).1) :=
              ENNReal.add_lt_add_left hU_fin hVlt
          _ = ε := add_tsub_cancel_of_le (le_of_lt hU_lt)
      refine ⟨OrderDual.toDual ⟨(OrderDual.ofDual U).1 ∪ V,
        (OrderDual.ofDual U).2.1.union hVopen, hUV_lt⟩, ?_, Set.subset_union_left⟩
      exact hAV.trans Set.subset_union_right
    obtain ⟨G, hG⟩ := hMA hCCC 𝒟 h𝒟_card h𝒟_dense
    let 𝒰 : Set (Set X) := (fun U : OpenMeasureLT μ ε => (OrderDual.ofDual U).1) '' (G : Set _)
    have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := by
      rintro _ ⟨U, -, rfl⟩
      exact (OrderDual.ofDual U).2.1
    have hcover : ⋃₀ 𝒜 ⊆ ⋃₀ 𝒰 := by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp hx
      obtain ⟨U, hUG, hAU⟩ := hG (D A) ⟨A, hA, rfl⟩
      exact Set.mem_sUnion.mpr ⟨(OrderDual.ofDual U).1, ⟨U, hUG, rfl⟩, hAU hxA⟩
    obtain ⟨𝒮, h𝒮count, h𝒮sub, h𝒮eq⟩ := TopologicalSpace.isOpen_sUnion_countable 𝒰 h𝒰_open
    by_cases h𝒮empty : 𝒮 = ∅
    · have : ⋃₀ 𝒜 = ∅ := Set.subset_eq_empty (hcover.trans (by rw [← h𝒮eq, h𝒮empty, Set.sUnion_empty])) rfl
      simp [this]
    · have h𝒮ne : 𝒮.Nonempty := Set.nonempty_iff_ne_empty.mpr h𝒮empty
      have : Nonempty 𝒮 := h𝒮ne.to_subtype
      have : Countable 𝒮 := h𝒮count.to_subtype
      obtain ⟨e, he_surj⟩ := exists_surjective_nat 𝒮
      have hmemG : ∀ k : ℕ, ∃ U ∈ G, (OrderDual.ofDual U).1 = (e k).1 := by
        intro k
        obtain ⟨U, hUG, hUeq⟩ := h𝒮sub (e k).2
        exact ⟨U, hUG, hUeq⟩
      choose g hgG hgeq using hmemG
      let acc : ℕ → Set X := fun n => ⋃ k ≤ n, (OrderDual.ofDual (g k)).1
      have hacc_mono : Monotone acc := by
        intro m n hmn x hx
        simp only [acc, Set.mem_iUnion] at hx ⊢
        obtain ⟨k, hk, hxk⟩ := hx
        exact ⟨k, hk.trans hmn, hxk⟩
      have hacc_le : ∀ n, μ (acc n) ≤ ε := by
        intro n
        have hex_ub : ∀ m : ℕ, ∃ V ∈ G, (⋃ k ≤ m, (OrderDual.ofDual (g k)).1) ⊆ (OrderDual.ofDual V).1 := by
          intro m
          induction m with
          | zero =>
            refine ⟨g 0, hgG 0, ?_⟩
            intro x hx
            simp only [Set.mem_iUnion] at hx
            obtain ⟨k, hk, hxk⟩ := hx
            have hk0 : k = 0 := Nat.le_zero.mp hk
            exact hk0 ▸ hxk
          | succ m ih =>
            obtain ⟨V₁, hV₁G, hV₁sub⟩ := ih
            obtain ⟨V₂, hV₂G, hV₂V₁, hV₂g⟩ := G.directed V₁ hV₁G (g (m + 1)) (hgG (m + 1))
            refine ⟨V₂, hV₂G, ?_⟩
            intro x hx
            simp only [Set.mem_iUnion] at hx
            obtain ⟨k, hk, hxk⟩ := hx
            rcases Nat.of_le_succ hk with hkm | rfl
            · exact hV₂V₁ (hV₁sub (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkm, hxk⟩⟩))
            · exact hV₂g hxk
        obtain ⟨V, -, hVsub⟩ := hex_ub n
        exact (measure_mono hVsub).trans (le_of_lt (OrderDual.ofDual V).2.2)
      have hacc_union : (⋃ n, acc n) = ⋃₀ 𝒰 := by
        rw [← h𝒮eq]
        apply Set.Subset.antisymm
        · refine Set.iUnion_subset fun n => Set.iUnion₂_subset fun k _ => ?_
          rw [hgeq k]
          exact Set.subset_sUnion_of_mem (e k).2
        · intro x hx
          obtain ⟨S, hS𝒮, hxS⟩ := Set.mem_sUnion.mp hx
          obtain ⟨k, hk⟩ := he_surj ⟨S, hS𝒮⟩
          refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨le_rfl, ?_⟩⟩⟩
          rw [hgeq k, hk]
          exact hxS
      have htend : Filter.Tendsto (fun n => μ (acc n)) Filter.atTop (𝓝 (μ (⋃₀ 𝒰))) := by
        rw [← hacc_union]
        exact tendsto_measure_iUnion_atTop hacc_mono
      have hμ𝒰 : μ (⋃₀ 𝒰) ≤ ε :=
        le_of_tendsto htend (Filter.Eventually.of_forall hacc_le)
      exact (measure_mono hcover).trans hμ𝒰
  by_contra hne
  have hpos : 0 < μ (⋃₀ 𝒜) := pos_iff_ne_zero.mpr hne
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
  have hn_ne : (n : ℝ≥0∞) ≠ 0 := by
    intro h0
    rw [h0, ENNReal.inv_zero] at hn
    exact not_top_lt hn
  have hle : μ (⋃₀ 𝒜) ≤ (n : ℝ≥0∞)⁻¹ :=
    hle_eps _ (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)) (ENNReal.inv_ne_top.mpr hn_ne)
  exact not_lt_of_ge hle hn

/-- **Lebesgue-null union consequence of `MA(κ)`** (Kunen Ch. II, Thm. 2.22): under `MA(κ)`,
every union of `≤ κ` Lebesgue-null subsets of `ℝ` has Lebesgue measure `0`. -/
theorem volume_sUnion_eq_zero_real {κ : Cardinal.{0}} (hMA : MartinAxiom κ)
    {𝒜 : Set (Set ℝ)} (h𝒜_card : #𝒜 ≤ κ) (h𝒜_null : ∀ A ∈ 𝒜, volume A = 0) :
    volume (⋃₀ 𝒜) = 0 :=
  measure_sUnion_eq_zero_of_outerRegular volume hMA h𝒜_card h𝒜_null

end TruthMines.Core.SetTheory.MartinAxiom
