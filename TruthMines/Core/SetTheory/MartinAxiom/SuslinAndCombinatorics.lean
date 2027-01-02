/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.Antichain
public import Mathlib.Order.Preorder.Chain
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Basic
public import TruthMines.Core.SetTheory.MartinAxiom.ForcingPosetAndMA

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Almost-Disjoint Coding, Cardinal Arithmetic, and Suslin's Hypothesis from Martin's Axiom

This module develops the combinatorial and set-theoretic consequences of Martin's Axiom following
Martin–Solovay (1970), Kunen (*Set Theory: An Introduction to Independence Proofs*, Ch. II,
Def. 1.1, Thm. 1.3, Lemma 2.17, Thm. 2.18, and §5: Defs. 5.1, 5.2, 5.4, 5.5, 5.8, Lemmas 5.6,
5.14), and Jech (*Set Theory*, Ch. 9, Defs. 9.15, 9.20, Lemma 9.21 & Ch. 16, Thms. 16.16, 16.20):

- `IsAlmostDisjoint`, `exists_almostDisjoint_continuum`: almost-disjoint families of infinite
  subsets of `ℕ` (Kunen Ch. II, Def. 1.1; Jech Ch. 9, Def. 9.20) and a ZFC construction of a
  continuum-sized almost-disjoint family via branches of the binary tree `2^{<ω}`
  (Kunen Ch. II, Thm. 1.3; Jech Ch. 9, Lemma 9.21).
- `almostDisjoint_coding`: **Almost-disjoint coding** (Martin–Solovay 1970; Kunen Ch. II,
  Lemma 2.17): under `MA(κ)` (`ℵ₀ ≤ κ`), every subfamily `ℬ ⊆ 𝒜` of an almost-disjoint family
  `𝒜` of cardinality `≤ κ` is coded by a single set `X : Set ℕ` via `A ∈ ℬ ↔ (X ∩ A).Finite`.
- `cardinal_pow_eq_continuum`: **Martin–Solovay cardinal arithmetic** (Kunen Ch. II, Thm. 2.18;
  Jech Thm. 16.20): under `MA(κ)` for any infinite cardinal `κ`, `2 ^ κ = 2 ^ ℵ₀`.
- `IsTree`, `treeHeight`, `treeLevel`, `IsOmegaOneTree`, `IsAronszajnTree`, `IsSuslinTree`:
  set-theoretic trees, ordinal heights, levels, `ω₁`-trees (Kunen Ch. II, Def. 5.5), Aronszajn
  trees (Kunen Ch. II, Def. 5.8; Jech Def. 9.15), and Suslin trees (`ω₁`-tree formulation, proved
  equivalent in `isSuslinTree_iff_uncountable` to Kunen's cardinality formulation in Ch. II,
  Def. 5.4 via Lemma 5.6).
- `isCCC_orderDual_of_isTree`, `no_suslinTree_of_martinAxiom_aleph_one`: **Suslin's Hypothesis
  from `MA(ℵ₁)`** (Kunen Ch. II, Lemma 5.14; Jech Thm. 16.16): pruning a Suslin tree to its
  uncountable-cone subtree and reversing the order yields a ccc forcing poset whose generic filter
  produces an uncountable chain, so `MA(ℵ₁)` implies there is no Suslin tree.
-/

@[expose] public section

set_option autoImplicit false

universe u

open Cardinal Order Ordinal Set

namespace TruthMines.Core.SetTheory.MartinAxiom

/-! ### Almost-Disjoint Families and Almost-Disjoint Coding -/

/-- A family `𝒜` of subsets of `ℕ` is **almost-disjoint** if every member is infinite and any
two distinct members have finite intersection. -/
def IsAlmostDisjoint (𝒜 : Set (Set ℕ)) : Prop :=
  (∀ A ∈ 𝒜, A.Infinite) ∧ 𝒜.Pairwise fun A B => (A ∩ B).Finite

theorem IsAlmostDisjoint.mono {𝒜 ℬ : Set (Set ℕ)} (h : IsAlmostDisjoint 𝒜) (hsub : ℬ ⊆ 𝒜) :
    IsAlmostDisjoint ℬ :=
  ⟨fun A hA => h.1 A (hsub hA), h.2.mono hsub⟩

/-- There exists an almost-disjoint family of infinite subsets of `ℕ` of cardinality `2 ^ ℵ₀`,
constructed from the branches of the binary tree `2^{<ω}`. -/
theorem exists_almostDisjoint_continuum :
    ∃ 𝒜 : Set (Set ℕ), IsAlmostDisjoint 𝒜 ∧ #𝒜 = 2 ^ ℵ₀ := by
  classical
  have hmk_list : #(List Bool) = #ℕ := by
    rw [Cardinal.mk_denumerable ℕ]
    exact le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk (List Bool))
  obtain ⟨e⟩ := Cardinal.eq.mp hmk_list
  let prefixOf : (ℕ → Bool) → ℕ → ℕ := fun f n => e (List.ofFn (fun i : Fin n => f i))
  have hprefix_inj : ∀ f : ℕ → Bool, Function.Injective (prefixOf f) := by
    intro f m n heq
    have hlist : List.ofFn (fun i : Fin m => f i) = List.ofFn (fun i : Fin n => f i) :=
      e.injective heq
    have hlen := congrArg List.length hlist
    simpa only [List.length_ofFn] using hlen
  let branch : (ℕ → Bool) → Set ℕ := fun f => Set.range (prefixOf f)
  have hbranch_inf : ∀ f : ℕ → Bool, (branch f).Infinite := fun f =>
    Set.infinite_range_of_injective (hprefix_inj f)
  have hbranch_inter_fin : ∀ f g : ℕ → Bool, f ≠ g → (branch f ∩ branch g).Finite := by
    intro f g hne
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    refine ((Finset.range (k + 1)).image (prefixOf f)).finite_toSet.subset ?_
    rintro x ⟨⟨m, rfl⟩, ⟨n, hmn⟩⟩
    have hlist : List.ofFn (fun i : Fin n => g i) = List.ofFn (fun i : Fin m => f i) :=
      e.injective hmn
    have hlen : n = m := by
      have := congrArg List.length hlist
      simpa only [List.length_ofFn] using this
    subst hlen
    have hn_le : n ≤ k := by
      by_contra hlt
      push Not at hlt
      have hget := congrArg (fun l : List Bool => l[k]?) hlist
      rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left hlt, dite_eq_left hlt] at hget
      exact hk (Option.some.inj hget).symm
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨n, Nat.lt_succ_of_le hn_le, rfl⟩
  have hbranch_inj : Function.Injective branch := by
    intro f g heq
    by_contra hne
    have hfin : (branch g).Finite := by
      have := hbranch_inter_fin f g hne
      rwa [heq, Set.inter_self] at this
    exact hbranch_inf g hfin
  refine ⟨Set.range branch, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact hbranch_inf f
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne
    exact hbranch_inter_fin f g (fun h => hne (congrArg branch h))
  · rw [Cardinal.mk_range_eq _ hbranch_inj, Cardinal.mk_pi, Cardinal.prod_const,
      Cardinal.mk_fintype, Fintype.card_bool, Cardinal.mk_denumerable]
    simp

/-- Auxiliary σ-centered forcing poset for almost-disjoint coding of a subfamily `ℬ` of an
almost-disjoint family `𝒜`. -/
private structure ADForcing (ℬ : Set (Set ℕ)) where
  stem : Finset ℕ
  avoid : Finset ℬ

private def ADForcing.le {ℬ : Set (Set ℕ)} (q p : ADForcing ℬ) : Prop :=
  p.stem ⊆ q.stem ∧ p.avoid ⊆ q.avoid ∧
    ∀ A ∈ p.avoid, ∀ n ∈ q.stem, n ∉ p.stem → n ∉ A.1

private local instance instPartialOrderADForcing {ℬ : Set (Set ℕ)} : PartialOrder (ADForcing ℬ) where
  le := ADForcing.le
  le_refl _ := ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ _ h1 h2 => False.elim (h2 h1)⟩
  le_trans r q p hrq hqp := by
    refine ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1, fun A hA n hnr hnp => ?_⟩
    by_cases hnq : n ∈ q.stem
    · exact hqp.2.2 A hA n hnq hnp
    · exact hrq.2.2 A (hqp.2.1 hA) n hnr hnq
  le_antisymm p q h1 h2 := by
    cases p; cases q
    simp only [ADForcing.le] at h1 h2
    congr 1
    · exact Finset.Subset.antisymm h2.1 h1.1
    · exact Finset.Subset.antisymm h2.2.1 h1.2.1

private lemma isSigmaCentered_adForcing (ℬ : Set (Set ℕ)) :
    IsSigmaCentered (ADForcing ℬ) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset ℕ)
  refine ⟨fun n => { p : ADForcing ℬ | p.stem = e n }, ?_, ?_⟩
  · ext p
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := he p.stem
    exact ⟨n, hn.symm⟩
  · intro n F hF
    refine ⟨⟨e n, F.biUnion ADForcing.avoid⟩, ?_⟩
    intro p hpF
    have hps : p.stem = e n := hF hpF
    refine ⟨by rw [hps], Finset.subset_biUnion_of_mem ADForcing.avoid hpF, ?_⟩
    intro _ _ m hm1 hm2
    exact False.elim (hm2 (hps.symm ▸ hm1))

/-- **Almost-Disjoint Coding Lemma** (Martin–Solovay 1970; Kunen Ch. II, Lemma 2.17):
under `MA(κ)` (`ℵ₀ ≤ κ`), if `𝒜` is an almost-disjoint family of infinite subsets of `ℕ` with
`#𝒜 ≤ κ`, then every subfamily `ℬ ⊆ 𝒜` is separated by a set `X : Set ℕ` that has finite
intersection with every `A ∈ ℬ` and infinite intersection with every `A ∈ 𝒜 \ ℬ`. -/
theorem almostDisjoint_coding {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hMA : MartinAxiom κ)
    {𝒜 : Set (Set ℕ)} (hAD : IsAlmostDisjoint 𝒜) (h𝒜_card : #𝒜 ≤ κ)
    {ℬ : Set (Set ℕ)} (hℬ_sub : ℬ ⊆ 𝒜) :
    ∃ X : Set ℕ, (∀ A ∈ ℬ, (X ∩ A).Finite) ∧ (∀ A ∈ 𝒜 \ ℬ, (X ∩ A).Infinite) := by
  classical
  have : Nonempty (ADForcing ℬ) := ⟨⟨∅, ∅⟩⟩
  have hCCC : IsCCC (ADForcing ℬ) := (isSigmaCentered_adForcing ℬ).isCCC
  let D : ℬ → Set (ADForcing ℬ) := fun A => { p | A ∈ p.avoid }
  let E : ↥(𝒜 \ ℬ) × ℕ → Set (ADForcing ℬ) := fun Cm =>
    { p | ∃ n ∈ p.stem, Cm.2 ≤ n ∧ n ∈ Cm.1.1 }
  let 𝒟 : Set (Set (ADForcing ℬ)) := Set.range D ∪ Set.range E
  have h𝒟_card : #𝒟 ≤ κ := by
    have hD_card : #(Set.range D) ≤ κ := by
      calc #(Set.range D) ≤ #ℬ := Cardinal.mk_range_le
        _ ≤ #𝒜 := Cardinal.mk_le_mk_of_subset hℬ_sub
        _ ≤ κ := h𝒜_card
    have hE_card : #(Set.range E) ≤ κ := by
      calc #(Set.range E) ≤ #(↥(𝒜 \ ℬ) × ℕ) := Cardinal.mk_range_le
        _ = #↥(𝒜 \ ℬ) * #ℕ := by simp [Cardinal.mk_prod]
        _ ≤ #𝒜 * ℵ₀ := by
            have h1 : #↥(𝒜 \ ℬ) ≤ #𝒜 := Cardinal.mk_le_mk_of_subset Set.sdiff_subset
            rw [Cardinal.mk_denumerable ℕ]
            gcongr
        _ ≤ κ * ℵ₀ := by gcongr
        _ = κ := Cardinal.mul_eq_left hκ hκ Cardinal.aleph0_ne_zero
    calc #𝒟 ≤ #(Set.range D) + #(Set.range E) := Cardinal.mk_union_le _ _
      _ ≤ κ + κ := add_le_add hD_card hE_card
      _ = κ := Cardinal.add_eq_self hκ
  have h𝒟_dense : ∀ S ∈ 𝒟, IsDense S := by
    rintro S (⟨A, rfl⟩ | ⟨⟨⟨C, hC𝒜, hCnotℬ⟩, m⟩, rfl⟩) p
    · refine ⟨⟨p.stem, insert A p.avoid⟩, Finset.mem_insert_self _ _,
        Finset.Subset.refl _, Finset.subset_insert _ _, fun _ _ _ h1 h2 => False.elim (h2 h1)⟩
    · let bad : Set ℕ :=
        (p.stem : Set ℕ) ∪ (⋃ A ∈ p.avoid, C ∩ A.1) ∪ (Finset.range m : Set ℕ)
      have hbad_fin : bad.Finite := by
        refine (p.stem.finite_toSet.union ?_).union (Finset.range m).finite_toSet
        have heq : (⋃ A ∈ p.avoid, C ∩ A.1) = ⋃ A : p.avoid, C ∩ A.1.1 := by
          ext x; simp
        rw [heq]
        refine Set.finite_iUnion fun A => ?_
        have hne : C ≠ A.1.1 := fun h => hCnotℬ (h ▸ A.1.2)
        exact hAD.2 hC𝒜 (hℬ_sub A.1.2) hne
      have hdiff_inf : (C \ bad).Infinite := (hAD.1 C hC𝒜).sdiff hbad_fin
      obtain ⟨n, hnC, hnbad⟩ := hdiff_inf.nonempty
      have hn_ge : m ≤ n := by
        by_contra hlt
        push Not at hlt
        exact hnbad (Or.inr (Finset.mem_range.mpr hlt))
      have hn_avoid : ∀ A ∈ p.avoid, n ∉ A.1 := by
        intro A hA hnA
        exact hnbad (Or.inl (Or.inr (Set.mem_biUnion hA ⟨hnC, hnA⟩)))
      refine ⟨⟨insert n p.stem, p.avoid⟩, ⟨n, Finset.mem_insert_self _ _, hn_ge, hnC⟩,
        Finset.subset_insert _ _, Finset.Subset.refl _, ?_⟩
      intro A hA k hk_ins hk_not
      rcases Finset.mem_insert.mp hk_ins with rfl | hk_old
      · exact hn_avoid A hA
      · exact False.elim (hk_not hk_old)
  obtain ⟨G, hG⟩ := hMA hCCC 𝒟 h𝒟_card h𝒟_dense
  let X : Set ℕ := ⋃ p ∈ G, (p.stem : Set ℕ)
  refine ⟨X, ?_, ?_⟩
  · intro A hA
    obtain ⟨p₀, hp₀G, hp₀A⟩ := hG (D ⟨A, hA⟩) (Or.inl ⟨⟨A, hA⟩, rfl⟩)
    refine p₀.stem.finite_toSet.subset ?_
    rintro n ⟨hnX, hnA⟩
    simp only [X, Set.mem_iUnion] at hnX
    obtain ⟨p₁, hp₁G, hnp₁⟩ := hnX
    obtain ⟨p₂, -, hp₂₀, hp₂₁⟩ := G.directed p₀ hp₀G p₁ hp₁G
    by_contra hnp₀
    exact hp₂₀.2.2 ⟨A, hA⟩ hp₀A n (hp₂₁.1 hnp₁) hnp₀ hnA
  · intro C hC hfin
    let m : ℕ := hfin.toFinset.sup id
    obtain ⟨p, hpG, n, hnp, hge, hnC⟩ := hG (E (⟨C, hC⟩, m + 1)) (Or.inr ⟨(⟨C, hC⟩, m + 1), rfl⟩)
    have hn_mem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨Set.mem_biUnion hpG hnp, hnC⟩
    have hn_le : n ≤ m := Finset.le_sup (f := id) hn_mem
    exact Nat.not_succ_le_self m (hge.trans hn_le)

/-- **Martin–Solovay Cardinal Arithmetic Theorem** (Martin–Solovay 1970; Kunen Ch. II, Thm. 2.18;
Jech Thm. 16.20): under `MA(κ)` for any infinite cardinal `κ`, `2 ^ κ = 2 ^ ℵ₀`. -/
theorem cardinal_pow_eq_continuum {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hMA : MartinAxiom κ) :
    (2 : Cardinal.{u}) ^ κ = (2 : Cardinal.{u}) ^ ℵ₀ := by
  apply le_antisymm _ (Cardinal.power_le_power_left (by simp) hκ)
  have hlt : κ < (2 ^ ℵ₀ : Cardinal.{u}) := hMA.lt_continuum
  obtain ⟨𝒜, hAD, h𝒜_card⟩ := exists_almostDisjoint_continuum
  have hle_lift : κ ≤ Cardinal.lift.{u} #𝒜 := by
    rw [h𝒜_card]
    simpa [Cardinal.lift_power, Cardinal.lift_aleph0] using le_of_lt hlt
  have hle_mk : #κ.out ≤ #(ULift.{u} 𝒜) := by
    rw [Cardinal.mk_out, Cardinal.mk_uLift]
    exact hle_lift
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle_mk
  let g : κ.out → 𝒜 := fun x => (f x).down
  have hginj : Function.Injective g := fun x y h => f.injective (ULift.down_injective h)
  let 𝒜₀ : Set (Set ℕ) := (Subtype.val ∘ g) '' Set.univ
  have h𝒜₀_sub : 𝒜₀ ⊆ 𝒜 := by
    rintro _ ⟨x, -, rfl⟩
    exact (g x).2
  have h𝒜₀_AD : IsAlmostDisjoint 𝒜₀ := hAD.mono h𝒜₀_sub
  have h𝒜₀_lift : Cardinal.lift.{u} #𝒜₀ = κ := by
    let e : κ.out ≃ 𝒜₀ :=
      { toFun := fun x => ⟨(g x).1, ⟨x, Set.mem_univ _, rfl⟩⟩
        invFun := fun y => y.2.choose
        left_inv := fun x => by
          have hspec := (⟨(g x).1, ⟨x, Set.mem_univ _, rfl⟩⟩ : 𝒜₀).2.choose_spec.2
          exact hginj (Subtype.ext hspec)
        right_inv := fun y => Subtype.ext y.2.choose_spec.2 }
    have hmk : #(ULift.{u} 𝒜₀) = #κ.out := Cardinal.mk_congr (Equiv.ulift.trans e.symm)
    rw [Cardinal.mk_uLift, Cardinal.mk_out] at hmk
    exact hmk
  let κ₀ : Cardinal.{0} := #𝒜₀
  have hκ₀_lift : Cardinal.lift.{u} κ₀ = κ := h𝒜₀_lift
  have hκ₀_inf : ℵ₀ ≤ κ₀ := by
    rw [← Cardinal.lift_le.{u}, Cardinal.lift_aleph0, hκ₀_lift]
    exact hκ
  have hMA₀ : MartinAxiom.{0} κ₀ := MartinAxiom.downLift.{u} (hκ₀_lift.symm ▸ hMA)
  have hcode : ∀ ℬ : Set 𝒜₀, ∃ X : Set ℕ,
      ∀ A : 𝒜₀, A ∈ ℬ ↔ (X ∩ A.1).Finite := by
    intro ℬ
    let ℬ' : Set (Set ℕ) := Subtype.val '' ℬ
    have hℬ'_sub : ℬ' ⊆ 𝒜₀ := by
      rintro _ ⟨A, -, rfl⟩
      exact A.2
    obtain ⟨X, hfin, hinf⟩ := almostDisjoint_coding hκ₀_inf hMA₀ h𝒜₀_AD le_rfl hℬ'_sub
    refine ⟨X, fun A => ⟨fun hA => hfin A.1 ⟨A, hA, rfl⟩, fun hXfin => ?_⟩⟩
    by_contra hnot
    have hnot' : A.1 ∉ ℬ' := by
      rintro ⟨B, hB, hBA⟩
      exact hnot (Subtype.ext hBA ▸ hB)
    exact hinf A.1 ⟨A.2, hnot'⟩ hXfin
  choose code hcode_spec using hcode
  have hcode_inj : Function.Injective code := by
    intro ℬ₁ ℬ₂ heq
    ext A
    rw [hcode_spec ℬ₁ A, hcode_spec ℬ₂ A, heq]
  have hpow₀ : (2 ^ κ₀ : Cardinal.{0}) ≤ (2 ^ ℵ₀ : Cardinal.{0}) := by
    have hle : #(Set 𝒜₀) ≤ #(Set ℕ) := Cardinal.mk_le_of_injective hcode_inj
    simpa [Cardinal.mk_set, Cardinal.mk_denumerable, κ₀] using hle
  calc (2 ^ κ : Cardinal.{u})
      = Cardinal.lift.{u} (2 ^ κ₀ : Cardinal.{0}) := by
          rw [Cardinal.lift_power, Cardinal.lift_ofNat, hκ₀_lift]
    _ ≤ Cardinal.lift.{u} (2 ^ ℵ₀ : Cardinal.{0}) := Cardinal.lift_le.mpr hpow₀
    _ = 2 ^ ℵ₀ := by simp

/-! ### Set-Theoretic Trees, Aronszajn Trees, and Suslin's Hypothesis -/

section Trees

/-- A partial order `(T, ≤)` is a **set-theoretic tree** if for every `t : T`, the set of strict
predecessors `Set.Iio t` is well-ordered by `<` (Kunen Ch. II, Def. 5.1). -/
def IsTree (T : Type*) [PartialOrder T] : Prop :=
  ∀ t : T, IsWellOrder (Set.Iio t) (fun x y => x.1 < y.1)

/-- In a tree, any two elements with a common upper bound are comparable. -/
theorem IsTree.comparable_of_le {T : Type*} [PartialOrder T] (hT : IsTree T)
    {s t u : T} (hs : s ≤ u) (ht : t ≤ u) : s ≤ t ∨ t ≤ s := by
  rcases eq_or_lt_of_le hs with rfl | hsu
  · exact Or.inr ht
  · rcases eq_or_lt_of_le ht with rfl | htu
    · exact Or.inl hs
    · have : IsWellOrder (Set.Iio u) (fun x y => x.1 < y.1) := hT u
      rcases trichotomous_of (fun x y : Set.Iio u => x.1 < y.1) ⟨s, hsu⟩ ⟨t, htu⟩ with
        hst | heq | hts
      · exact Or.inl (le_of_lt hst)
      · exact Or.inl (le_of_eq (congrArg Subtype.val heq))
      · exact Or.inr (le_of_lt hts)

/-- The **ordinal height** of a node `t` in a tree `T`: the order type of its strict predecessors. -/
noncomputable def treeHeight {T : Type u} [PartialOrder T] (hT : IsTree T) (t : T) : Ordinal.{u} :=
  @Ordinal.type (Set.Iio t) (fun x y => x.1 < y.1) (hT t)

/-- The `α`-th **level** of a tree `T`. -/
def treeLevel {T : Type u} [PartialOrder T] (hT : IsTree T) (α : Ordinal.{u}) : Set T :=
  { t : T | treeHeight hT t = α }

/-- For `s < t`, the order type of `Set.Iio s` equals `Ordinal.typein` of `⟨s, hst⟩` in `Set.Iio t`. -/
theorem treeHeight_eq_typein {T : Type u} [PartialOrder T] (hT : IsTree T)
    {s t : T} (hst : s < t) :
    treeHeight hT s =
      @Ordinal.typein (Set.Iio t) (fun x y => x.1 < y.1) (hT t) ⟨s, hst⟩ := by
  let _ : IsWellOrder (Set.Iio s) (fun x y => x.1 < y.1) := hT s
  let _ : IsWellOrder (Set.Iio t) (fun x y => x.1 < y.1) := hT t
  let iso : RelIso (fun x y : Set.Iio s => x.1 < y.1)
      (Subrel (fun x y : Set.Iio t => x.1 < y.1) { y : Set.Iio t | y.1 < s }) :=
    { toFun := fun x => ⟨⟨x.1, x.2.trans hst⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_rel_iff' := Iff.rfl }
  exact Ordinal.type_eq.mpr ⟨iso⟩

/-- The height function on a tree is strictly monotone. -/
theorem treeHeight_strictMono {T : Type u} [PartialOrder T] (hT : IsTree T) :
    StrictMono (treeHeight hT) := by
  intro s t hst
  rw [treeHeight_eq_typein hT hst]
  let _ : IsWellOrder (Set.Iio t) (fun x y => x.1 < y.1) := hT t
  exact Ordinal.typein_lt_type (fun x y : Set.Iio t => x.1 < y.1) ⟨s, hst⟩

/-- Every level of a tree is an order-antichain. -/
theorem isAntichain_treeLevel {T : Type u} [PartialOrder T] (hT : IsTree T) (α : Ordinal.{u}) :
    IsAntichain (· ≤ ·) (treeLevel hT α) := by
  intro s hs t ht hne hle
  have hlt : s < t := lt_of_le_of_ne hle hne
  have hht : treeHeight hT s < treeHeight hT t := treeHeight_strictMono hT hlt
  have hs' : treeHeight hT s = α := hs
  have ht' : treeHeight hT t = α := ht
  rw [hs', ht'] at hht
  exact lt_irrefl α hht

/-- Every node of height `> α` has a strict predecessor of exact height `α`. -/
theorem exists_lt_treeHeight_eq {T : Type u} [PartialOrder T] (hT : IsTree T)
    {t : T} {α : Ordinal.{u}} (hα : α < treeHeight hT t) :
    ∃ s : T, s < t ∧ treeHeight hT s = α := by
  let _ : IsWellOrder (Set.Iio t) (fun x y => x.1 < y.1) := hT t
  obtain ⟨⟨s, hst⟩, hs⟩ := Ordinal.typein_surj (fun x y : Set.Iio t => x.1 < y.1) hα
  exact ⟨s, hst, (treeHeight_eq_typein hT hst).trans hs⟩

/-- Every node in a tree lies above a node of height `0`. -/
theorem exists_le_treeHeight_zero {T : Type u} [PartialOrder T] (hT : IsTree T) (t : T) :
    ∃ s : T, s ≤ t ∧ treeHeight hT s = 0 := by
  rcases eq_or_lt_of_le (zero_le (a := treeHeight hT t)) with h0 | hpos
  · exact ⟨t, le_rfl, h0.symm⟩
  · obtain ⟨s, hst, hs0⟩ := exists_lt_treeHeight_eq hT hpos
    exact ⟨s, le_of_lt hst, hs0⟩

/-- A node in a tree has height `< ω₁` iff its set of strict predecessors is countable. -/
theorem treeHeight_lt_omega1_iff {T : Type u} [PartialOrder T] (hT : IsTree T) (t : T) :
    treeHeight hT t < (ℵ₁ : Cardinal.{u}).ord ↔ (Set.Iio t).Countable := by
  let _ : IsWellOrder (Set.Iio t) (fun x y => x.1 < y.1) := hT t
  rw [Cardinal.lt_ord, treeHeight, Ordinal.card_type, Cardinal.lt_aleph_one_iff,
    Cardinal.le_aleph0_iff_set_countable]

/-- An **`ω₁`-tree** is a tree in which every node has countable height (`< ω₁`), every level
indexed by a countable ordinal `α < ω₁` is nonempty, and every level is countable
(Kunen Ch. II, Def. 5.5, specialized to `κ = ω₁`). -/
def IsOmegaOneTree (T : Type u) [PartialOrder T] : Prop :=
  ∃ hT : IsTree T,
    (∀ t : T, treeHeight hT t < (ℵ₁ : Cardinal.{u}).ord) ∧
    (∀ α < (ℵ₁ : Cardinal.{u}).ord, (treeLevel hT α).Nonempty) ∧
    (∀ α : Ordinal.{u}, (treeLevel hT α).Countable)

/-- An **Aronszajn tree** is an `ω₁`-tree with no uncountable chain
(Kunen Ch. II, Def. 5.8, specialized to `κ = ω₁`; Jech Ch. 9, Def. 9.15). -/
def IsAronszajnTree (T : Type u) [PartialOrder T] : Prop :=
  IsOmegaOneTree T ∧ ∀ C : Set T, IsChain (· ≤ ·) C → C.Countable

/-- A **Suslin tree** is an `ω₁`-tree with no uncountable chains and no uncountable antichains
(the `ω₁`-tree formulation of an `ω₁`-Suslin tree; by `isSuslinTree_iff_uncountable`, equivalent
to Kunen Ch. II, Def. 5.4 via Lemma 5.6). -/
def IsSuslinTree (T : Type u) [PartialOrder T] : Prop :=
  IsOmegaOneTree T ∧
    (∀ C : Set T, IsChain (· ≤ ·) C → C.Countable) ∧
    (∀ A : Set T, IsAntichain (· ≤ ·) A → A.Countable)

theorem IsSuslinTree.isAronszajnTree {T : Type u} [PartialOrder T] (h : IsSuslinTree T) :
    IsAronszajnTree T :=
  ⟨h.1, h.2.1⟩

/-- Every `ω₁`-tree is uncountable. -/
theorem IsOmegaOneTree.uncountable {T : Type u} [PartialOrder T] (h : IsOmegaOneTree T) :
    ¬ Countable T := by
  rcases h with ⟨hT, _, hne, _⟩
  intro hcount
  let w1 := (ℵ₁ : Cardinal.{u}).ord
  choose f hf using fun i : w1.ToType =>
    hne (Ordinal.typein (α := w1.ToType) LT.lt i) (by
      have := Ordinal.typein_lt_type (α := w1.ToType) LT.lt i
      rwa [Ordinal.type_toType] at this)
  have hfinj : Function.Injective f := by
    intro i j heq
    have hi : treeHeight hT (f i) = Ordinal.typein (α := w1.ToType) LT.lt i := hf i
    have hj : treeHeight hT (f j) = Ordinal.typein (α := w1.ToType) LT.lt j := hf j
    have htype : Ordinal.typein (α := w1.ToType) LT.lt i =
        Ordinal.typein (α := w1.ToType) LT.lt j := by
      rw [← hi, ← hj, heq]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (ne_of_lt ((Ordinal.typein_lt_typein (α := w1.ToType) LT.lt).mpr hlt) htype)
    · rfl
    · exact False.elim (ne_of_gt ((Ordinal.typein_lt_typein (α := w1.ToType) LT.lt).mpr hgt) htype)
  have hle : #w1.ToType ≤ #T := Cardinal.mk_le_of_injective hfinj
  rw [Cardinal.mk_ord_toType] at hle
  exact not_lt_of_ge (hle.trans Cardinal.mk_le_aleph0) Cardinal.aleph0_lt_aleph_one

theorem IsSuslinTree.uncountable {T : Type u} [PartialOrder T] (h : IsSuslinTree T) :
    ¬ Countable T :=
  h.1.uncountable

/-- Equivalence between the `ω₁`-tree formulation `IsSuslinTree` and Kunen's cardinality
definition of an `ω₁`-Suslin tree (Kunen Ch. II, Def. 5.4 & Lemma 5.6): a partial order `T` is a
Suslin tree iff it is an uncountable tree with no uncountable chains and no uncountable
order-antichains. -/
theorem isSuslinTree_iff_uncountable {T : Type u} [PartialOrder T] :
    IsSuslinTree T ↔
      IsTree T ∧ ¬ Countable T ∧
      (∀ C : Set T, IsChain (· ≤ ·) C → C.Countable) ∧
      (∀ A : Set T, IsAntichain (· ≤ ·) A → A.Countable) := by
  constructor
  · intro h
    exact ⟨h.1.choose, h.uncountable, h.2.1, h.2.2⟩
  · rintro ⟨hT, hunc, hchains, hanti⟩
    refine ⟨⟨hT, ?_, ?_, ?_⟩, hchains, hanti⟩
    · intro t
      rw [treeHeight_lt_omega1_iff]
      apply hchains
      intro x hx y hy _
      exact hT.comparable_of_le (le_of_lt hx) (le_of_lt hy)
    · intro α hα
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hlt_all : ∀ t : T, treeHeight hT t < α := by
        intro t
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · have : t ∈ treeLevel hT α := heq.symm
          rw [hempty] at this
          exact this
        · obtain ⟨s, -, hsα⟩ := exists_lt_treeHeight_eq hT hlt
          have : s ∈ treeLevel hT α := hsα
          rw [hempty] at this
          exact this
      have hα_count : Countable α.ToType := by
        rw [← Cardinal.mk_le_aleph0_iff]
        have hcard_eq : #α.ToType = α.card := by
          rw [← Ordinal.card_type (α := α.ToType) LT.lt, Ordinal.type_toType]
        rw [hcard_eq]
        exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hα)
      have hcov : (Set.univ : Set T) =
          ⋃ i : α.ToType, treeLevel hT (Ordinal.typein (α := α.ToType) LT.lt i) := by
        ext t
        simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
        have htα : treeHeight hT t < Ordinal.type (α := α.ToType) LT.lt := by
          rw [Ordinal.type_toType]
          exact hlt_all t
        obtain ⟨i, hi⟩ := Ordinal.typein_surj (α := α.ToType) LT.lt htα
        exact ⟨i, hi.symm⟩
      have huniv_count : (Set.univ : Set T).Countable := by
        rw [hcov]
        exact Set.countable_iUnion fun i => hanti _ (isAntichain_treeLevel hT _)
      exact hunc (Set.countable_univ_iff.mp huniv_count)
    · intro α
      exact hanti _ (isAntichain_treeLevel hT α)

/-- In a reversed tree `Tᵒᵈ`, forcing antichains coincide with order-antichains of `T`. -/
theorem isForcingAntichain_orderDual_iff_of_isTree {T : Type*} [PartialOrder T] (hT : IsTree T)
    {A : Set Tᵒᵈ} :
    IsForcingAntichain A ↔ IsAntichain (· ≤ ·) (OrderDual.ofDual '' A) := by
  constructor
  · rintro hA _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hle
    exact hA hx hy (fun h => hne (congrArg OrderDual.ofDual h)) ⟨y, hle, le_rfl⟩
  · intro hord x hx y hy hne ⟨z, hzx, hzy⟩
    have hne' : OrderDual.ofDual x ≠ OrderDual.ofDual y := fun h =>
      hne (OrderDual.ofDual.injective h)
    rcases hT.comparable_of_le hzx hzy with hxy | hyx
    · exact hord ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne' hxy
    · exact hord ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ hne'.symm hyx

/-- A reversed tree `Tᵒᵈ` is ccc iff `T` has no uncountable order-antichain. -/
theorem isCCC_orderDual_iff_of_isTree {T : Type*} [PartialOrder T] (hT : IsTree T) :
    IsCCC Tᵒᵈ ↔ ∀ A : Set T, IsAntichain (· ≤ ·) A → A.Countable := by
  constructor
  · intro hCCC A hA
    let A' : Set Tᵒᵈ := OrderDual.toDual '' A
    have himg : OrderDual.ofDual '' A' = A := by
      ext t; simp [A']
    have hA' : IsForcingAntichain A' :=
      (isForcingAntichain_orderDual_iff_of_isTree hT).mpr (himg.symm ▸ hA)
    have hc := hCCC A' hA'
    exact himg ▸ hc.image OrderDual.ofDual
  · intro hanti A hA
    have hc := hanti _ ((isForcingAntichain_orderDual_iff_of_isTree hT).mp hA)
    have : Countable (OrderDual.ofDual '' A) := hc.to_subtype
    have : Countable A := Function.Injective.countable
      (f := fun x : A => (⟨OrderDual.ofDual x.1, ⟨x.1, x.2, rfl⟩⟩ : OrderDual.ofDual '' A))
      (fun x y h => Subtype.ext (OrderDual.ofDual.injective (congrArg (Subtype.val : (OrderDual.ofDual '' A) → T) h)))
    exact Set.countable_coe_iff.mp ‹Countable A›

/-- Reversing a tree with no uncountable order-antichains yields a ccc forcing poset. -/
theorem isCCC_orderDual_of_isTree {T : Type*} [PartialOrder T] (hT : IsTree T)
    (hanti : ∀ A : Set T, IsAntichain (· ≤ ·) A → A.Countable) :
    IsCCC Tᵒᵈ :=
  (isCCC_orderDual_iff_of_isTree hT).mpr hanti

/-- **Suslin's Hypothesis from `MA(ℵ₁)`** (Kunen Ch. II, Lemma 5.14; Jech Thm. 16.16):
`MA(ℵ₁)` implies that there is no Suslin tree. -/
theorem no_suslinTree_of_martinAxiom_aleph_one (hMA : MartinAxiom.{u} ℵ₁)
    {T : Type u} [PartialOrder T] : ¬ IsSuslinTree T := by
  intro hSuslin
  have hT_unc : ¬ Countable T := hSuslin.uncountable
  rcases hSuslin with ⟨⟨hT, hlt_w1, _, hlevel_count⟩, hchains, hanti⟩
  let w1 : Ordinal.{u} := (ℵ₁ : Cardinal.{u}).ord
  -- Prune `T` to the downward-closed subtree `T'` of nodes with uncountable cones.
  let cone : T → Set T := fun t => { s : T | t ≤ s }
  let T' : Set T := { t : T | ¬ (cone t).Countable }
  have hT'_ne : T'.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hall_count : ∀ t : T, (cone t).Countable := by
      intro t
      by_contra hunc
      have : t ∈ T' := hunc
      rw [hempty] at this
      exact this
    have hcov : (Set.univ : Set T) = ⋃ s ∈ treeLevel hT 0, cone s := by
      ext t
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      obtain ⟨s, hst, hs0⟩ := exists_le_treeHeight_zero hT t
      exact ⟨s, hs0, hst⟩
    have huniv_count : (Set.univ : Set T).Countable := by
      rw [hcov]
      exact (hlevel_count 0).biUnion fun s _ => hall_count s
    exact hT_unc (Set.countable_univ_iff.mp huniv_count)
  have hT'_tree : IsTree T' := by
    intro t
    have hwo : IsWellOrder (Set.Iio t.1) (fun x y => x.1 < y.1) := hT t.1
    let emb : Set.Iio t → Set.Iio t.1 := fun x => ⟨x.1.1, x.2⟩
    have hemb_inj : Function.Injective emb := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : Set.Iio t.1 → T) h))
    exact
      { trichotomous := fun x y h1 h2 => hemb_inj (hwo.trichotomous (emb x) (emb y) h1 h2)
        wf := InvImage.wf emb hwo.wf }
  have hT'_anti : ∀ A : Set T', IsAntichain (· ≤ ·) A → A.Countable := by
    intro A hA
    have hval : IsAntichain (· ≤ ·) (Subtype.val '' A) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hle
      exact hA hx hy (fun h => hne (congrArg Subtype.val h)) hle
    have hc := hanti _ hval
    have : Countable (Subtype.val '' A) := hc.to_subtype
    have : Countable A := Function.Injective.countable
      (f := fun x : A => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : Subtype.val '' A))
      (fun x y h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : (Subtype.val '' A) → T) h)))
    exact Set.countable_coe_iff.mp ‹Countable A›
  have hCCC : IsCCC T'ᵒᵈ := isCCC_orderDual_of_isTree hT'_tree hT'_anti
  have : Nonempty T'ᵒᵈ := ⟨OrderDual.toDual ⟨hT'_ne.choose, hT'_ne.choose_spec⟩⟩
  -- For each `α < ω₁`, `D_α = { t ∈ T' | α ≤ treeHeight hT t }` is dense in `T'ᵒᵈ`.
  let D : w1.ToType → Set T'ᵒᵈ := fun i =>
    { t : T'ᵒᵈ | Ordinal.typein (α := w1.ToType) LT.lt i ≤ treeHeight hT (OrderDual.ofDual t).1 }
  have hD_dense : ∀ i : w1.ToType, IsDense (D i) := by
    intro i t₀
    let α : Ordinal.{u} := Ordinal.typein (α := w1.ToType) LT.lt i
    have hα_lt : α < w1 := by
      have := Ordinal.typein_lt_type (α := w1.ToType) LT.lt i
      rwa [Ordinal.type_toType] at this
    let t : T := (OrderDual.ofDual t₀).1
    have ht_cone : ¬ (cone t).Countable := (OrderDual.ofDual t₀).2
    by_cases hle : α ≤ treeHeight hT t
    · exact ⟨t₀, hle, le_rfl⟩
    · push Not at hle
      have hα_count : Countable α.ToType := by
        rw [← Cardinal.mk_le_aleph0_iff]
        have hcard_eq : #α.ToType = α.card := by
          rw [← Ordinal.card_type (α := α.ToType) LT.lt, Ordinal.type_toType]
        rw [hcard_eq]
        exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hα_lt)
      let below : Set T := { x : T | treeHeight hT x < α }
      have hbelow_cov : below =
          ⋃ j : α.ToType, treeLevel hT (Ordinal.typein (α := α.ToType) LT.lt j) := by
        ext x
        simp only [below, Set.mem_ofPred_eq, Set.mem_iUnion, treeLevel]
        constructor
        · intro hx
          have hx' : treeHeight hT x < Ordinal.type (α := α.ToType) LT.lt := by
            rw [Ordinal.type_toType]; exact hx
          obtain ⟨j, hj⟩ := Ordinal.typein_surj (α := α.ToType) LT.lt hx'
          exact ⟨j, hj.symm⟩
        · rintro ⟨j, hj⟩
          rw [hj]
          have := Ordinal.typein_lt_type (α := α.ToType) LT.lt j
          rwa [Ordinal.type_toType] at this
      have hbelow_count : below.Countable := by
        rw [hbelow_cov]
        exact Set.countable_iUnion fun j => hlevel_count _
      let above : Set T := { x ∈ cone t | α ≤ treeHeight hT x }
      have habove_unc : ¬ above.Countable := by
        intro hc
        have hsub : cone t ⊆ below ∪ above := by
          intro x hx
          rcases lt_or_ge (treeHeight hT x) α with hlt | hge
          · exact Or.inl hlt
          · exact Or.inr ⟨hx, hge⟩
        exact ht_cone ((hbelow_count.union hc).mono hsub)
      let L : Set T := cone t ∩ treeLevel hT α
      have habove_cov : above ⊆ ⋃ x ∈ L, cone x := by
        intro y ⟨hty, hαy⟩
        rcases eq_or_lt_of_le hαy with heq | hlt_y
        · exact Set.mem_biUnion ⟨hty, heq.symm⟩ le_rfl
        · obtain ⟨x, hxy, hxα⟩ := exists_lt_treeHeight_eq hT hlt_y
          have hcomp : t ≤ x ∨ x ≤ t := hT.comparable_of_le hty (le_of_lt hxy)
          have htx : t ≤ x := by
            rcases hcomp with h1 | h2
            · exact h1
            · exfalso
              rcases eq_or_lt_of_le h2 with rfl | hxt
              · exact ne_of_lt hle hxα
              · exact not_lt_of_ge (le_of_lt hle) (hxα ▸ treeHeight_strictMono hT hxt)
          exact Set.mem_biUnion ⟨htx, hxα⟩ (le_of_lt hxy)
      have hL_count : L.Countable := (hlevel_count α).mono Set.inter_subset_right
      have hex_x : ∃ x ∈ L, ¬ (cone x).Countable := by
        by_contra hall
        push Not at hall
        exact habove_unc ((hL_count.biUnion hall).mono habove_cov)
      obtain ⟨x, ⟨htx, hxα⟩, hxunc⟩ := hex_x
      exact ⟨OrderDual.toDual ⟨x, hxunc⟩, le_of_eq hxα.symm, htx⟩
  -- Apply `MA(ℵ₁)` to `(T'ᵒᵈ, { D i | i : ω₁.ToType })`.
  have hcard : #(Set.range D) ≤ (ℵ₁ : Cardinal.{u}) := by
    calc #(Set.range D) ≤ #w1.ToType := Cardinal.mk_range_le
      _ = ℵ₁ := Cardinal.mk_ord_toType ℵ₁
  have hdense : ∀ E ∈ Set.range D, IsDense E := by
    rintro _ ⟨i, rfl⟩
    exact hD_dense i
  obtain ⟨G, hG⟩ := hMA hCCC (Set.range D) hcard hdense
  -- The underlying set of `G` in `T` is a chain of `T`.
  let C : Set T := (fun t : T'ᵒᵈ => (OrderDual.ofDual t).1) '' (G : Set T'ᵒᵈ)
  have hC_chain : IsChain (· ≤ ·) C := by
    rintro _ ⟨x, hxG, rfl⟩ _ ⟨y, hyG, rfl⟩ _
    obtain ⟨z, -, hzx, hzy⟩ := G.directed x hxG y hyG
    exact hT.comparable_of_le hzx hzy
  have hC_count : C.Countable := hchains C hC_chain
  -- Since `C` is countable and `ω₁` is regular, heights in `C` are bounded below `ω₁`.
  have hC_card_lt : #C < w1.cof := by
    rw [Cardinal.isRegular_aleph_one.cof_ord]
    exact (Cardinal.le_aleph0_iff_set_countable.mpr hC_count).trans_lt Cardinal.aleph0_lt_aleph_one
  let β : Ordinal.{u} := ⨆ x : C, (treeHeight hT x.1 + 1)
  have hβ_lt : β < w1 :=
    Ordinal.iSup_add_one_lt_of_lt_cof hC_card_lt fun x => hlt_w1 x.1
  have hβ_lt' : β < Ordinal.type (α := w1.ToType) LT.lt := by
    rwa [Ordinal.type_toType]
  obtain ⟨i, hi⟩ := Ordinal.typein_surj (α := w1.ToType) LT.lt hβ_lt'
  obtain ⟨t, htG, htD⟩ := hG (D i) ⟨i, rfl⟩
  have htC : (OrderDual.ofDual t).1 ∈ C := ⟨t, htG, rfl⟩
  have hlt_β : treeHeight hT (OrderDual.ofDual t).1 < β := by
    have h1 : treeHeight hT (OrderDual.ofDual t).1 < treeHeight hT (OrderDual.ofDual t).1 + 1 :=
      Order.lt_succ _
    have h2 : treeHeight hT (OrderDual.ofDual t).1 + 1 ≤ β :=
      Ordinal.le_iSup (fun x : C => treeHeight hT x.1 + 1) ⟨(OrderDual.ofDual t).1, htC⟩
    exact h1.trans_le h2
  have hβ_le : β ≤ treeHeight hT (OrderDual.ofDual t).1 := hi ▸ htD
  exact not_lt_of_ge hβ_le hlt_β

end Trees

end TruthMines.Core.SetTheory.MartinAxiom
