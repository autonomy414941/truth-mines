/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Group

/-!
# Frobenius Complements, Frobenius Kernel Sets, and Frobenius Permutation Groups

This module develops the group-theoretic and permutation-group foundations of Frobenius groups
following J.-P. Serre (*Linear Representations of Finite Groups*, §8.5), I. M. Isaacs (*Character
Theory of Finite Groups*, Chapter 7), and D. J. S. Robinson (*A Course in the Theory of Groups*,
§8.5.5).

## Main Definitions

* `IsFrobeniusComplement H`: a proper nontrivial subgroup `H` of `G` satisfying the malnormality
  condition `H ⊓ g H g⁻¹ = ⊥` for every `g ∉ H`.
* `frobeniusKernelSet H`: the set `{1} ∪ {x : G | ∀ g : G, g⁻¹ * x * g ∉ H}` consisting of the
  identity together with all elements lying in no conjugate of `H`.
* `IsFrobeniusAction G X`: a transitive `G`-action on `X` with proper nontrivial point stabilizers
  such that every non-identity element of `G` fixes at most one point of `X`.

## Main Results

* `isFrobeniusComplement_iff`: equivalence between the subgroup-intersection and pointwise
  malnormality definitions of `IsFrobeniusComplement`.
* `IsFrobeniusComplement.normalizer_eq_self`: every Frobenius complement is self-normalizing.
* `IsFrobeniusComplement.card_frobeniusKernelSet`: `Nat.card (frobeniusKernelSet H) = H.index`.
* `IsFrobeniusComplement.card_dvd_index_sub_one` and `IsFrobeniusComplement.coprime_index_card`:
  `H` acts freely by conjugation on `frobeniusKernelSet H \ {1}`, hence `|H| ∣ [G : H] - 1`
  and `Nat.Coprime [G : H] |H|`.
* `IsFrobeniusAction.isFrobeniusComplement_stabilizer`,
  `IsFrobeniusAction.frobeniusKernelSet_stabilizer`, and
  `IsFrobeniusComplement.isFrobeniusAction_quotient`: equivalence between subgroup Frobenius
  complements and transitive Frobenius permutation groups.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.RepresentationTheory.FrobeniusKernel

section SubgroupDefinition

variable {G : Type*} [Group G]

/-- A subgroup `H` of `G` is a **Frobenius complement** if it is proper, nontrivial, and
disjoint from all of its distinct conjugates: `H ⊓ g H g⁻¹ = ⊥` for every `g ∉ H`
(Serre §8.5; Isaacs Ch. 7; Robinson §8.5.5). -/
def IsFrobeniusComplement (H : Subgroup G) : Prop :=
  H ≠ ⊥ ∧ H ≠ ⊤ ∧ ∀ g : G, g ∉ H → H ⊓ Subgroup.map (MulAut.conj g).toMonoidHom H = ⊥

/-- Pointwise malnormality characterization of `IsFrobeniusComplement`. -/
theorem isFrobeniusComplement_iff {H : Subgroup G} :
    IsFrobeniusComplement H ↔
      H ≠ ⊥ ∧ H ≠ ⊤ ∧ ∀ g : G, g ∉ H → ∀ h ∈ H, g * h * g⁻¹ ∈ H → h = 1 := by
  constructor
  · rintro ⟨hbot, htop, hdisj⟩
    refine ⟨hbot, htop, fun g hg h hh hconj => ?_⟩
    have hmem : g * h * g⁻¹ ∈ H ⊓ Subgroup.map (MulAut.conj g).toMonoidHom H :=
      ⟨hconj, ⟨h, hh, rfl⟩⟩
    rw [hdisj g hg, Subgroup.mem_bot] at hmem
    simpa [mul_assoc] using congrArg (fun x => g⁻¹ * x * g) hmem
  · rintro ⟨hbot, htop, hpt⟩
    refine ⟨hbot, htop, fun g hg => ?_⟩
    rw [eq_bot_iff]
    rintro x ⟨hxH, ⟨h, hh, rfl⟩⟩
    have h1 : h = 1 := hpt g hg h hh hxH
    simp [h1]

namespace IsFrobeniusComplement

variable {H : Subgroup G}

theorem ne_bot (hH : IsFrobeniusComplement H) : H ≠ ⊥ := hH.1

theorem ne_top (hH : IsFrobeniusComplement H) : H ≠ ⊤ := hH.2.1

theorem inf_conj_eq_bot (hH : IsFrobeniusComplement H) {g : G} (hg : g ∉ H) :
    H ⊓ Subgroup.map (MulAut.conj g).toMonoidHom H = ⊥ :=
  hH.2.2 g hg

theorem eq_one_of_conj_mem (hH : IsFrobeniusComplement H) {g h : G}
    (hg : g ∉ H) (hh : h ∈ H) (hconj : g * h * g⁻¹ ∈ H) : h = 1 :=
  (isFrobeniusComplement_iff.mp hH).2.2 g hg h hh hconj

theorem mem_of_conj_mem (hH : IsFrobeniusComplement H) {g h : G}
    (hh : h ∈ H) (hne : h ≠ 1) (hconj : g * h * g⁻¹ ∈ H) : g ∈ H := by
  by_contra hg
  exact hne (hH.eq_one_of_conj_mem hg hh hconj)

theorem conj_mem_iff (hH : IsFrobeniusComplement H) {g h : G}
    (hh : h ∈ H) (hne : h ≠ 1) : g * h * g⁻¹ ∈ H ↔ g ∈ H :=
  ⟨hH.mem_of_conj_mem hh hne, fun hg => H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)⟩

theorem inv_conj_mem_iff (hH : IsFrobeniusComplement H) {g h : G}
    (hh : h ∈ H) (hne : h ≠ 1) : g⁻¹ * h * g ∈ H ↔ g ∈ H := by
  have hiff := hH.conj_mem_iff (g := g⁻¹) hh hne
  simpa using hiff

/-- Every Frobenius complement is self-normalizing: `N_G(H) = H`. -/
theorem normalizer_eq_self (hH : IsFrobeniusComplement H) :
    Subgroup.normalizer (H : Set G) = H := by
  apply le_antisymm _ H.le_normalizer
  intro g hg
  obtain ⟨h, hh, hne⟩ : ∃ h ∈ H, h ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hH.ne_bot
    exact eq_bot_iff.mpr hall
  have hconj : g * h * g⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.mp hg h).mp hh
  exact hH.mem_of_conj_mem hh hne hconj

/-- Any conjugate of a Frobenius complement is again a Frobenius complement. -/
theorem conj (hH : IsFrobeniusComplement H) (x : G) :
    IsFrobeniusComplement (Subgroup.map (MulAut.conj x).toMonoidHom H) := by
  rw [isFrobeniusComplement_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro hbot
    apply hH.ne_bot
    rw [eq_bot_iff]
    intro h hh
    have hx : x * h * x⁻¹ ∈ Subgroup.map (MulAut.conj x).toMonoidHom H := ⟨h, hh, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hx
    have h1 := congrArg (fun y => x⁻¹ * y * x) hx
    simpa [mul_assoc] using h1
  · intro htop
    apply hH.ne_top
    rw [eq_top_iff]
    intro g _
    have hx : x * g * x⁻¹ ∈ Subgroup.map (MulAut.conj x).toMonoidHom H := by
      rw [htop]; trivial
    rcases hx with ⟨h, hh, heq⟩
    have h1 : h = g := by
      have := congrArg (fun y => x⁻¹ * y * x) heq
      simpa [mul_assoc] using this
    exact h1 ▸ hh
  · intro g hg y hy hgy
    rcases hy with ⟨h, hh, rfl⟩
    rcases hgy with ⟨h', hh', heq⟩
    have hconj : (x⁻¹ * g * x) * h * (x⁻¹ * g * x)⁻¹ ∈ H := by
      have : (x⁻¹ * g * x) * h * (x⁻¹ * g * x)⁻¹ = h' := by
        have := congrArg (fun z => x⁻¹ * z * x) heq.symm
        simpa [mul_assoc] using this
      rw [this]
      exact hh'
    have hnot : x⁻¹ * g * x ∉ H := by
      intro hmem
      apply hg
      refine ⟨x⁻¹ * g * x, hmem, ?_⟩
      change x * (x⁻¹ * g * x) * x⁻¹ = g
      group
    have hh1 : h = 1 := hH.eq_one_of_conj_mem hnot hh hconj
    simp [hh1]

/-- Conjugates of `H` indexed by distinct left cosets intersect trivially. -/
theorem conj_inf_conj_eq_bot (hH : IsFrobeniusComplement H) {x y : G} (hxy : x⁻¹ * y ∉ H) :
    Subgroup.map (MulAut.conj x).toMonoidHom H ⊓ Subgroup.map (MulAut.conj y).toMonoidHom H = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨⟨h₁, hh₁, rfl⟩, ⟨h₂, hh₂, heq⟩⟩
  have hconj : (x⁻¹ * y) * h₂ * (x⁻¹ * y)⁻¹ ∈ H := by
    have : (x⁻¹ * y) * h₂ * (x⁻¹ * y)⁻¹ = h₁ := by
      have := congrArg (fun w => x⁻¹ * w * x) heq
      simpa [mul_assoc] using this
    rw [this]
    exact hh₁
  have h2 : h₂ = 1 := hH.eq_one_of_conj_mem hxy hh₂ hconj
  have hz : (MulAut.conj x).toMonoidHom h₁ = 1 := by
    rw [← heq, h2, map_one]
  simpa [Subgroup.mem_bot] using hz

/-- If a nontrivial conjugate `x * h * x⁻¹` (`h ∈ H \ {1}`) lies in `y H y⁻¹`, then `x` and `y`
represent the same left coset of `H`. -/
theorem quotient_eq_of_conj_mem (hH : IsFrobeniusComplement H) {x y h : G}
    (hh : h ∈ H) (hne : h ≠ 1) (hmem : x * h * x⁻¹ ∈ Subgroup.map (MulAut.conj y).toMonoidHom H) :
    (x : G ⧸ H) = (y : G ⧸ H) := by
  rw [QuotientGroup.eq]
  by_contra hxy
  have hbot := hH.conj_inf_conj_eq_bot hxy
  have hz : x * h * x⁻¹ ∈
      Subgroup.map (MulAut.conj x).toMonoidHom H ⊓ Subgroup.map (MulAut.conj y).toMonoidHom H :=
    ⟨⟨h, hh, rfl⟩, hmem⟩
  rw [hbot, Subgroup.mem_bot] at hz
  apply hne
  have := congrArg (fun w => x⁻¹ * w * x) hz
  simpa [mul_assoc] using this

theorem one_lt_card [Finite G] (hH : IsFrobeniusComplement H) : 1 < Nat.card H := by
  have hpos : 0 < Nat.card H := Nat.card_pos
  by_contra hle
  push Not at hle
  have h1 : Nat.card H = 1 := le_antisymm hle hpos
  have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
  apply hH.ne_bot
  rw [eq_bot_iff]
  intro h hh
  have : (⟨h, hh⟩ : H) = 1 := Subsingleton.elim _ _
  exact congrArg Subtype.val this

theorem one_lt_index [Finite G] (hH : IsFrobeniusComplement H) : 1 < H.index := by
  have hpos : 0 < H.index := Nat.card_pos (α := G ⧸ H)
  by_contra hle
  push Not at hle
  have h1 : H.index = 1 := le_antisymm hle hpos
  exact hH.ne_top (Subgroup.index_eq_one.mp h1)

end IsFrobeniusComplement

end SubgroupDefinition

section KernelSet

variable {G : Type*} [Group G]

/-- The **Frobenius kernel carrier** associated with a subgroup `H ≤ G`:
the identity together with all elements of `G` lying in no conjugate of `H`. -/
def frobeniusKernelSet (H : Subgroup G) : Set G :=
  {1} ∪ {x : G | ∀ g : G, g⁻¹ * x * g ∉ H}

@[simp]
theorem one_mem_frobeniusKernelSet (H : Subgroup G) : (1 : G) ∈ frobeniusKernelSet H :=
  Or.inl rfl

theorem mem_frobeniusKernelSet_iff {H : Subgroup G} {x : G} :
    x ∈ frobeniusKernelSet H ↔ x = 1 ∨ ∀ g : G, g⁻¹ * x * g ∉ H :=
  Iff.rfl

theorem mem_frobeniusKernelSet_iff_conj {H : Subgroup G} {x : G} :
    x ∈ frobeniusKernelSet H ↔ x = 1 ∨ ∀ g : G, g * x * g⁻¹ ∉ H := by
  simp only [mem_frobeniusKernelSet_iff]
  constructor <;> rintro (rfl | hx)
  · exact Or.inl rfl
  · exact Or.inr fun g => by simpa using hx g⁻¹
  · exact Or.inl rfl
  · exact Or.inr fun g => by simpa using hx g⁻¹

/-- Set-theoretic expression of `frobeniusKernelSet H` as `{1}` union the complement of the
union of all conjugates of `H`. -/
theorem frobeniusKernelSet_eq_union_compl (H : Subgroup G) :
    frobeniusKernelSet H =
      {1} ∪ (⋃ g : G, (Subgroup.map (MulAut.conj g).toMonoidHom H : Set G))ᶜ := by
  ext x
  simp only [frobeniusKernelSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    Set.mem_compl_iff, Set.mem_iUnion, SetLike.mem_coe, Subgroup.mem_map]
  refine or_congr_right ⟨fun hx ⟨g, h, hh, hgh⟩ => ?_, fun hx g hg => ?_⟩
  · apply hx g
    have : g⁻¹ * x * g = h := by
      have := congrArg (fun y => g⁻¹ * y * g) hgh.symm
      simpa [mul_assoc] using this
    rw [this]
    exact hh
  · refine hx ⟨g, g⁻¹ * x * g, hg, ?_⟩
    change g * (g⁻¹ * x * g) * g⁻¹ = x
    group

theorem conj_mem_frobeniusKernelSet {H : Subgroup G} {x : G}
    (hx : x ∈ frobeniusKernelSet H) (g : G) : g * x * g⁻¹ ∈ frobeniusKernelSet H := by
  rcases hx with rfl | hx
  · simp
  · right
    intro y hy
    apply hx (g⁻¹ * y)
    simpa [mul_assoc] using hy

theorem inv_mem_frobeniusKernelSet {H : Subgroup G} {x : G}
    (hx : x ∈ frobeniusKernelSet H) : x⁻¹ ∈ frobeniusKernelSet H := by
  rcases hx with rfl | hx
  · simp
  · right
    intro g hg
    apply hx g
    have : g⁻¹ * x * g = (g⁻¹ * x⁻¹ * g)⁻¹ := by group
    rw [this]
    exact H.inv_mem hg

theorem eq_one_of_mem_frobeniusKernelSet_of_mem {H : Subgroup G} {x : G}
    (hxK : x ∈ frobeniusKernelSet H) (hxH : x ∈ H) : x = 1 := by
  rcases hxK with rfl | hx
  · rfl
  · exact (hx 1 (by simpa using hxH)).elim

theorem notMem_of_mem_frobeniusKernelSet_of_ne_one {H : Subgroup G} {x : G}
    (hxK : x ∈ frobeniusKernelSet H) (hne : x ≠ 1) : x ∉ H :=
  fun hxH => hne (eq_one_of_mem_frobeniusKernelSet_of_mem hxK hxH)

theorem frobeniusKernelSet_inter_self (H : Subgroup G) :
    frobeniusKernelSet H ∩ (H : Set G) = {1} := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  exact ⟨fun ⟨hK, hH⟩ => eq_one_of_mem_frobeniusKernelSet_of_mem hK hH,
    fun h => h ▸ ⟨one_mem_frobeniusKernelSet H, H.one_mem⟩⟩

theorem frobeniusKernelSet_inter_conj (H : Subgroup G) (g : G) :
    frobeniusKernelSet H ∩ (Subgroup.map (MulAut.conj g).toMonoidHom H : Set G) = {1} := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxK, h, hh, rfl⟩
    have hx' : h ∈ frobeniusKernelSet H := by
      have := conj_mem_frobeniusKernelSet hxK g⁻¹
      simpa [mul_assoc] using this
    have h1 : h = 1 := eq_one_of_mem_frobeniusKernelSet_of_mem hx' hh
    simp [h1]
  · rintro rfl
    exact ⟨one_mem_frobeniusKernelSet H, Subgroup.one_mem _⟩

end KernelSet

section Counting

variable {G : Type*} [Group G] [Finite G]

namespace IsFrobeniusComplement

/-- Explicit bijection between `(G ⧸ H) × (H \ {1})` and the complement of
`frobeniusKernelSet H` in `G`. -/
private noncomputable def equivComplFrobeniusKernelSet {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    (G ⧸ H) × {h : H // (h : G) ≠ 1} ≃ {x : G // x ∉ frobeniusKernelSet H} := by
  refine Equiv.ofBijective
    (fun p => ⟨p.1.out * (p.2.1 : G) * p.1.out⁻¹, ?_⟩) ⟨?_, ?_⟩
  · intro hmem
    rcases hmem with h1 | hall
    · apply p.2.2
      have := congrArg (fun y => p.1.out⁻¹ * y * p.1.out) h1
      simpa [mul_assoc] using this
    · apply hall p.1.out
      simp [mul_assoc]
  · intro ⟨q₁, ⟨h₁, hh₁⟩⟩ ⟨q₂, ⟨h₂, hh₂⟩⟩ heq
    have hval : q₁.out * (h₁ : G) * q₁.out⁻¹ = q₂.out * (h₂ : G) * q₂.out⁻¹ :=
      congrArg Subtype.val heq
    have hq_eq : (q₁.out : G ⧸ H) = (q₂.out : G ⧸ H) :=
      hH.quotient_eq_of_conj_mem h₁.2 hh₁ ⟨h₂, h₂.2, hval.symm⟩
    have hq : q₁ = q₂ := by
      simpa [Quotient.out_eq] using hq_eq
    subst hq
    have hh : (h₁ : G) = (h₂ : G) := by
      have := congrArg (fun y => q₁.out⁻¹ * y * q₁.out) hval
      simpa [mul_assoc] using this
    ext
    · rfl
    · exact hh
  · intro ⟨x, hx⟩
    have hne : x ≠ 1 := fun h1 => hx (h1 ▸ one_mem_frobeniusKernelSet H)
    have hex : ∃ g : G, g⁻¹ * x * g ∈ H := by
      by_contra hno
      push Not at hno
      exact hx (Or.inr hno)
    obtain ⟨g, hg⟩ := hex
    let q : G ⧸ H := (g : G ⧸ H)
    have hqg : q.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq q)
    let hval : G := q.out⁻¹ * x * q.out
    have hh_mem : hval ∈ H := by
      have heq : hval = (q.out⁻¹ * g) * (g⁻¹ * x * g) * (q.out⁻¹ * g)⁻¹ := by
        dsimp [hval]; group
      rw [heq]
      exact H.mul_mem (H.mul_mem hqg hg) (H.inv_mem hqg)
    have hh_ne : hval ≠ 1 := by
      intro h1
      apply hne
      have := congrArg (fun y => q.out * y * q.out⁻¹) h1
      simpa [hval, mul_assoc] using this
    refine ⟨(q, ⟨⟨hval, hh_mem⟩, hh_ne⟩), ?_⟩
    ext
    change q.out * (q.out⁻¹ * x * q.out) * q.out⁻¹ = x
    group

/-- Cardinality of the complement of `frobeniusKernelSet H`: `|G \ K| = [G : H] * (|H| - 1)`. -/
theorem card_compl_frobeniusKernelSet {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    Nat.card {x : G // x ∉ frobeniusKernelSet H} = H.index * (Nat.card H - 1) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [← Nat.card_congr hH.equivComplFrobeniusKernelSet, Nat.card_prod]
  have h1 : Nat.card (G ⧸ H) = H.index := rfl
  have h2 : Nat.card {h : H // (h : G) ≠ 1} = Nat.card H - 1 := by
    have hcard : Nat.card {h : H // (h : G) ≠ 1} = Fintype.card {h : H // h ≠ 1} := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr
        { toFun := fun ⟨h, hh⟩ => ⟨h, fun h1 => hh (congrArg Subtype.val h1)⟩
          invFun := fun ⟨h, hh⟩ => ⟨h, fun h1 => hh (Subtype.ext h1)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card]
  rw [h1, h2]

/-- The Frobenius kernel set has exact cardinality `[G : H]` (Serre §8.5; Isaacs Ch. 7). -/
theorem card_frobeniusKernelSet {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    Nat.card (frobeniusKernelSet H) = H.index := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hcompl : Fintype.card {x : G // x ∉ frobeniusKernelSet H} =
      Fintype.card G - Fintype.card (frobeniusKernelSet H) :=
    Fintype.card_subtype_compl (fun x => x ∈ frobeniusKernelSet H)
  have hle : Fintype.card (frobeniusKernelSet H) ≤ Fintype.card G :=
    Fintype.card_subtype_le (fun x => x ∈ frobeniusKernelSet H)
  have hsum : Nat.card (frobeniusKernelSet H) + Nat.card {x : G // x ∉ frobeniusKernelSet H} =
      Nat.card G := by
    simp only [Nat.card_eq_fintype_card]
    omega
  have hlag : H.index * Nat.card H = Nat.card G := Subgroup.index_mul_card H
  have hpos : 1 ≤ Nat.card H := Nat.card_pos
  have h1 : Nat.card H = 1 + (Nat.card H - 1) := by omega
  have hsplit : H.index * Nat.card H = H.index + H.index * (Nat.card H - 1) := by
    conv_lhs => rw [h1]
    rw [Nat.mul_add, mul_one]
  rw [hH.card_compl_frobeniusKernelSet] at hsum
  omega

omit [Finite G] in
/-- Every nontrivial element of `H` acts without fixed points by conjugation on
`frobeniusKernelSet H \ {1}`. -/
theorem conj_ne_self_of_mem_frobeniusKernelSet {H : Subgroup G} (hH : IsFrobeniusComplement H)
    {h x : G} (hh : h ∈ H) (hhne : h ≠ 1) (hx : x ∈ frobeniusKernelSet H) (hxne : x ≠ 1) :
    h * x * h⁻¹ ≠ x := by
  intro heq
  have hconj : x⁻¹ * h * x ∈ H := by
    have : x⁻¹ * h * x = h := by
      have := congrArg (fun y => x⁻¹ * y * h) heq
      simpa [mul_assoc] using this
    rw [this]
    exact hh
  have hxH : x ∈ H := (hH.inv_conj_mem_iff hh hhne).mp hconj
  exact notMem_of_mem_frobeniusKernelSet_of_ne_one hx hxne hxH

/-- The order of a Frobenius complement divides `[G : H] - 1`, since `H` acts freely by
conjugation on `frobeniusKernelSet H \ {1}` (Isaacs Ch. 7; Robinson §8.5.5). -/
theorem card_dvd_index_sub_one {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    Nat.card H ∣ H.index - 1 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let K' := {x : G // x ∈ frobeniusKernelSet H ∧ x ≠ 1}
  let action : MulAction H K' :=
    { smul := fun h x => ⟨h.1 * x.1 * h.1⁻¹,
        ⟨conj_mem_frobeniusKernelSet x.2.1 h.1, fun h1 => x.2.2 (by
          have := congrArg (fun y => h.1⁻¹ * y * h.1) h1
          simpa [mul_assoc] using this)⟩⟩
      one_smul := fun x => Subtype.ext (by change (1 : G) * x.1 * (1 : G)⁻¹ = x.1; simp)
      mul_smul := fun h₁ h₂ x => Subtype.ext (by
        change (h₁.1 * h₂.1) * x.1 * (h₁.1 * h₂.1)⁻¹ = h₁.1 * (h₂.1 * x.1 * h₂.1⁻¹) * h₁.1⁻¹
        group) }
  let _ : MulAction H K' := action
  have hstab : ∀ x : K', MulAction.stabilizer H x = ⊥ := by
    intro x
    rw [eq_bot_iff]
    intro h hh
    have hsmul : h.1 * x.1 * h.1⁻¹ = x.1 := congrArg Subtype.val hh
    by_contra hne
    have hval_ne : (h : G) ≠ 1 := fun h1 => hne (Subtype.ext h1)
    exact hH.conj_ne_self_of_mem_frobeniusKernelSet h.2 hval_ne x.2.1 x.2.2 hsmul
  have horb_card : ∀ x : K', Nat.card (MulAction.orbit H x) = Nat.card H := by
    intro x
    have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x
    have hstab1 : Nat.card (MulAction.stabilizer H x) = 1 := by
      rw [hstab x, Subgroup.card_bot]
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hstab1, mul_one] at hmul
    exact hmul
  have hdvd : Nat.card H ∣ Fintype.card K' := by
    let π : K' → MulAction.orbitRel.Quotient H K' := Quotient.mk''
    have hpart : Fintype.card K' =
        ∑ q : MulAction.orbitRel.Quotient H K', Fintype.card {x : K' // π x = q} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv π).symm
    rw [hpart]
    have hterm : ∀ q : MulAction.orbitRel.Quotient H K',
        Nat.card H ∣ Fintype.card {x : K' // π x = q} := by
      intro q
      induction q using Quotient.inductionOn' with
      | h x =>
        have heq : Fintype.card {y : K' // π y = Quotient.mk'' x} =
            Nat.card (MulAction.orbit H x) := by
          rw [Nat.card_eq_fintype_card]
          refine Fintype.card_congr
            { toFun := fun ⟨y, hy⟩ => ⟨y, Quotient.exact' hy⟩
              invFun := fun ⟨y, hy⟩ => ⟨y, Quotient.sound' hy⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        rw [heq, horb_card x]
    have hdvd_finset : ∀ s : Finset (MulAction.orbitRel.Quotient H K'),
        Nat.card H ∣ ∑ q ∈ s, Fintype.card {x : K' // π x = q} := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact Nat.dvd_add (hterm a) ih
    exact hdvd_finset Finset.univ
  have hK'_card : Fintype.card K' = H.index - 1 := by
    have h1 : Fintype.card K' = Fintype.card {x : frobeniusKernelSet H // x.1 ≠ 1} :=
      Fintype.card_congr
        { toFun := fun ⟨x, hxK, hxne⟩ => ⟨⟨x, hxK⟩, hxne⟩
          invFun := fun ⟨⟨x, hxK⟩, hxne⟩ => ⟨x, hxK, hxne⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have h2 : Fintype.card {x : frobeniusKernelSet H // x.1 ≠ 1} =
        Fintype.card {x : frobeniusKernelSet H // x ≠ ⟨1, one_mem_frobeniusKernelSet H⟩} :=
      Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, fun h => hx (congrArg Subtype.val h)⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, fun h => hx (Subtype.ext h)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [h1, h2, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card,
      hH.card_frobeniusKernelSet]
  rwa [hK'_card] at hdvd

/-- The index `[G : H]` and the order `|H|` of a Frobenius complement are coprime. -/
theorem coprime_index_card {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    Nat.Coprime H.index (Nat.card H) := by
  obtain ⟨k, hk⟩ := hH.card_dvd_index_sub_one
  have hidx : H.index = k * Nat.card H + 1 := by
    have hpos : 1 ≤ H.index := Nat.card_pos (α := G ⧸ H)
    have : H.index = Nat.card H * k + 1 := by omega
    rwa [mul_comm] at this
  rw [hidx, Nat.coprime_comm]
  exact (Nat.coprime_mul_right_add_right (Nat.card H) 1 k).mpr (Nat.coprime_one_right _)

end IsFrobeniusComplement

end Counting

section PermutationCharacterization

variable {G X : Type*} [Group G] [MulAction G X]

/-- A **Frobenius permutation action** of `G` on `X`: a transitive action with proper nontrivial
point stabilizers such that every non-identity element of `G` fixes at most one point of `X`
(Serre §8.5; Isaacs Ch. 7; Robinson §8.5.5). -/
def IsFrobeniusAction (G : Type*) (X : Type*) [Group G] [MulAction G X] : Prop :=
  MulAction.IsPretransitive G X ∧
    (∃ x : X, MulAction.stabilizer G x ≠ ⊥) ∧
    (∃ x : X, MulAction.stabilizer G x ≠ ⊤) ∧
    ∀ g : G, g ≠ 1 → ∀ x y : X, g • x = x → g • y = y → x = y

/-- Equivalent formulation of `IsFrobeniusAction` in terms of `Nontrivial X` and existence of
a non-identity element fixing a point. -/
theorem isFrobeniusAction_iff :
    IsFrobeniusAction G X ↔
      MulAction.IsPretransitive G X ∧
        Nontrivial X ∧
        (∃ g : G, g ≠ 1 ∧ ∃ x : X, g • x = x) ∧
        ∀ g : G, g ≠ 1 → ∀ x y : X, g • x = x → g • y = y → x = y := by
  constructor
  · rintro ⟨htrans, ⟨x₁, hbot⟩, ⟨x₂, htop⟩, hfix⟩
    refine ⟨htrans, ?_, ?_, hfix⟩
    · refine ⟨x₂, ?_⟩
      by_contra hall
      push Not at hall
      apply htop
      rw [eq_top_iff]
      intro g _
      exact (hall (g • x₂)).symm
    · obtain ⟨g, hg, hne⟩ : ∃ g ∈ MulAction.stabilizer G x₁, g ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hbot (eq_bot_iff.mpr hall)
      exact ⟨g, hne, x₁, hg⟩
  · rintro ⟨htrans, ⟨x₁, x₂, hne⟩, ⟨g, hgne, x₀, hgx₀⟩, hfix⟩
    refine ⟨htrans, ⟨x₀, ?_⟩, ⟨x₁, ?_⟩, hfix⟩
    · intro hbot
      have : g ∈ (⊥ : Subgroup G) := hbot ▸ hgx₀
      exact hgne this
    · intro htop
      obtain ⟨t, ht⟩ := htrans.exists_smul_eq x₁ x₂
      have ht_stab : t ∈ MulAction.stabilizer G x₁ := by rw [htop]; trivial
      exact hne (ht_stab.symm.trans ht)

namespace IsFrobeniusAction

/-- In a Frobenius permutation action, every point stabilizer is a Frobenius complement. -/
theorem isFrobeniusComplement_stabilizer (hact : IsFrobeniusAction G X) (x : X) :
    IsFrobeniusComplement (MulAction.stabilizer G x) := by
  rcases hact with ⟨htrans, ⟨x₁, hbot⟩, ⟨x₂, htop⟩, hfix⟩
  rw [isFrobeniusComplement_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro hxbot
    obtain ⟨t, rfl⟩ := htrans.exists_smul_eq x₁ x
    apply hbot
    rw [eq_bot_iff]
    intro g hg
    have hconj : t * g * t⁻¹ ∈ MulAction.stabilizer G (t • x₁) := by
      change (t * g * t⁻¹) • (t • x₁) = t • x₁
      rw [mul_smul, mul_smul, inv_smul_smul, hg]
    rw [hxbot, Subgroup.mem_bot] at hconj
    have := congrArg (fun y => t⁻¹ * y * t) hconj
    simpa [mul_assoc] using this
  · intro hxtop
    obtain ⟨t, rfl⟩ := htrans.exists_smul_eq x₂ x
    apply htop
    rw [eq_top_iff]
    intro g _
    have hconj : t * g * t⁻¹ ∈ MulAction.stabilizer G (t • x₂) := by
      rw [hxtop]; trivial
    change (t * g * t⁻¹) • (t • x₂) = t • x₂ at hconj
    rw [mul_smul, mul_smul, inv_smul_smul] at hconj
    exact MulAction.injective t hconj
  · intro g hg h hh hconj
    by_contra hne
    have hfix_x : (g * h * g⁻¹) • x = x := hconj
    have hfix_gx : (g * h * g⁻¹) • (g • x) = g • x := by
      rw [mul_smul, mul_smul, inv_smul_smul, hh]
    have hgh_ne : g * h * g⁻¹ ≠ 1 := by
      intro h1
      apply hne
      have := congrArg (fun y => g⁻¹ * y * g) h1
      simpa [mul_assoc] using this
    have hgx_eq : g • x = x := (hfix (g * h * g⁻¹) hgh_ne x (g • x) hfix_x hfix_gx).symm
    exact hg hgx_eq

/-- In a Frobenius permutation action, the Frobenius kernel set of any point stabilizer is
precisely `{1}` union the set of fixed-point-free elements of `G`. -/
theorem frobeniusKernelSet_stabilizer (hact : IsFrobeniusAction G X) (x : X) :
    frobeniusKernelSet (MulAction.stabilizer G x) = {1} ∪ {g : G | ∀ y : X, g • y ≠ y} := by
  ext g
  simp only [frobeniusKernelSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    MulAction.mem_stabilizer_iff]
  refine or_congr_right ⟨fun h y hy => ?_, fun h t ht => ?_⟩
  · obtain ⟨t, rfl⟩ := hact.1.exists_smul_eq x y
    apply h t
    rw [mul_smul, mul_smul, hy, inv_smul_smul]
  · apply h (t • x)
    have := congrArg (t • ·) ht
    simpa [mul_smul] using this

/-- In a finite Frobenius permutation action, the index of every point stabilizer equals `|X|`. -/
theorem index_stabilizer_eq_card [Finite G] [Finite X] (hact : IsFrobeniusAction G X) (x : X) :
    (MulAction.stabilizer G x).index = Nat.card X := by
  have heq : (G ⧸ MulAction.stabilizer G x) ≃ X :=
    (MulAction.orbitEquivQuotientStabilizer G x).symm.trans
      { toFun := fun y => y.1
        invFun := fun y => ⟨y, hact.1.exists_smul_eq x y⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact Nat.card_congr heq

end IsFrobeniusAction

/-- Conversely, the left multiplication action of `G` on the coset space `G ⧸ H` of any Frobenius
complement `H` is a Frobenius permutation action. -/
theorem IsFrobeniusComplement.isFrobeniusAction_quotient {H : Subgroup G}
    (hH : IsFrobeniusComplement H) : IsFrobeniusAction G (G ⧸ H) := by
  let q₀ : G ⧸ H := ((1 : G) : G ⧸ H)
  have hstab1 : MulAction.stabilizer G q₀ = H := by
    ext g
    rw [MulAction.mem_stabilizer_iff]
    change ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H
    rw [mul_one, QuotientGroup.eq]
    simp
  refine ⟨inferInstance, ⟨q₀, hstab1.symm ▸ hH.ne_bot⟩, ⟨q₀, hstab1.symm ▸ hH.ne_top⟩, ?_⟩
  intro g hgne q₁ q₂ hq₁ hq₂
  induction q₁ using Quotient.inductionOn' with
  | h x =>
    induction q₂ using Quotient.inductionOn' with
    | h y =>
      have hx : x⁻¹ * g * x ∈ H := by
        have h1 : (g * x : G ⧸ H) = (x : G ⧸ H) := hq₁
        rw [QuotientGroup.eq] at h1
        have hinv : ((g * x)⁻¹ * x)⁻¹ ∈ H := H.inv_mem h1
        have heq : ((g * x)⁻¹ * x)⁻¹ = x⁻¹ * g * x := by group
        rwa [heq] at hinv
      have hy : y⁻¹ * g * y ∈ H := by
        have h2 : (g * y : G ⧸ H) = (y : G ⧸ H) := hq₂
        rw [QuotientGroup.eq] at h2
        have hinv : ((g * y)⁻¹ * y)⁻¹ ∈ H := H.inv_mem h2
        have heq : ((g * y)⁻¹ * y)⁻¹ = y⁻¹ * g * y := by group
        rwa [heq] at hinv
      have hxne : x⁻¹ * g * x ≠ 1 := by
        intro h1
        apply hgne
        have := congrArg (fun w => x * w * x⁻¹) h1
        simpa [mul_assoc] using this
      have hmem_y : x * (x⁻¹ * g * x) * x⁻¹ ∈ Subgroup.map (MulAut.conj y).toMonoidHom H := by
        refine ⟨y⁻¹ * g * y, hy, ?_⟩
        change y * (y⁻¹ * g * y) * y⁻¹ = x * (x⁻¹ * g * x) * x⁻¹
        group
      exact hH.quotient_eq_of_conj_mem hx hxne hmem_y

end PermutationCharacterization

end TruthMines.Core.RepresentationTheory.FrobeniusKernel
