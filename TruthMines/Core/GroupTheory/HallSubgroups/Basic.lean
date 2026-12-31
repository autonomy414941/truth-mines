/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# $\pi$-Groups, Hall $\pi$-Subgroups, and Minimal Normal Subgroups of Solvable Groups

This file defines $\pi$-groups and Hall $\pi$-subgroups for an arbitrary set of primes `π : Set ℕ`
over Mathlib's `Subgroup G`, and establishes their foundational properties following
D. J. S. Robinson, *A Course in the Theory of Groups* (2nd ed., GTM 80, §9.1) and
I. M. Isaacs, *Finite Group Theory* (GSM 92, Ch. 3).

## Main definitions

- `TruthMines.Core.GroupTheory.HallSubgroups.IsPiGroup`: a group `G` is a $\pi$-group if every
  element has finite order whose prime divisors all belong to `π`.
- `TruthMines.Core.GroupTheory.HallSubgroups.IsHallSubgroup`: a subgroup `H : Subgroup G` is a
  Hall $\pi$-subgroup of `G` if `H` is a $\pi$-group of finite index whose index has no prime
  divisor in `π`.

## Main results

- `isPiGroup_iff_card`: for a finite group `G`, `IsPiGroup π G` holds iff every prime divisor of
  `Nat.card G` lies in `π`.
- `isPiGroup_singleton_iff_isPGroup`: for a prime `p`, `IsPiGroup {p} G ↔ IsPGroup p G`.
- `isHallSubgroup_singleton_iff_exists_sylow`: for a prime `p` and finite `G`, Hall `{p}`-subgroups
  coincide with Sylow `p`-subgroups.
- `exists_isHallSubgroup_iff_coprime`: a subgroup `H` of a finite group `G` is a Hall $\pi$-subgroup
  for some `π` iff `Nat.Coprime (Nat.card H) H.index`.
- `IsHallSubgroup.subgroupOf_normal` and `IsHallSubgroup.map_quotientMk`: intersection with a
  normal subgroup and image in a quotient preserve Hall $\pi$-subgroups.
- `IsHallSubgroup.inf_of_union` and `mul_eq_univ_of_coprime_index`: two subgroups of coprime index
  satisfy `H * K = G` and `(H ⊓ K).index = H.index * K.index`; in particular, if `H₁, H₂` are Hall
  `π₁`- and `π₂`-subgroups with every prime divisor of `|G|` in `π₁ ∪ π₂`, then `H₁ ⊓ H₂` is a
  Hall `(π₁ ∩ π₂)`-subgroup.
- `exists_minimal_normal_isPGroup_of_isSolvable`: every nontrivial finite solvable group admits a
  minimal normal subgroup that is an elementary abelian `p`-group.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise commutatorElement

namespace TruthMines.Core.GroupTheory.HallSubgroups

section IsPiGroup

variable {G H : Type*} [Group G] [Group H]

/-- A group `G` is a `π`-group (for `π : Set ℕ`) if every element has finite order and every prime
divisor of its order belongs to `π`. -/
def IsPiGroup (π : Set ℕ) (G : Type*) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g ∧ ∀ p : ℕ, p.Prime → p ∣ orderOf g → p ∈ π

theorem IsPiGroup.mono {π₁ π₂ : Set ℕ} (hπ : π₁ ⊆ π₂) (hG : IsPiGroup π₁ G) :
    IsPiGroup π₂ G := fun g =>
  ⟨(hG g).1, fun p hp hdvd => hπ ((hG g).2 p hp hdvd)⟩

theorem IsPiGroup.of_injective {π : Set ℕ} (f : H →* G) (hf : Function.Injective f)
    (hG : IsPiGroup π G) : IsPiGroup π H := by
  intro x
  obtain ⟨hfin, hprime⟩ := hG (f x)
  rw [orderOf_injective f hf x] at hprime
  refine ⟨?_, hprime⟩
  rw [← orderOf_pos_iff, ← orderOf_injective f hf x, orderOf_pos_iff]
  exact hfin

theorem IsPiGroup.of_surjective {π : Set ℕ} (f : G →* H) (hf : Function.Surjective f)
    (hG : IsPiGroup π G) : IsPiGroup π H := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨hfin, hprime⟩ := hG x
  have hfin' : IsOfFinOrder (f x) := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩
  exact ⟨hfin', fun p hp hdvd => hprime p hp (hdvd.trans (orderOf_map_dvd f x))⟩

theorem IsPiGroup.of_mulEquiv {π : Set ℕ} (e : G ≃* H) (hG : IsPiGroup π G) :
    IsPiGroup π H :=
  hG.of_surjective e.toMonoidHom e.surjective

theorem isPiGroup_iff_of_mulEquiv {π : Set ℕ} (e : G ≃* H) :
    IsPiGroup π G ↔ IsPiGroup π H :=
  ⟨fun h => h.of_mulEquiv e, fun h => h.of_mulEquiv e.symm⟩

theorem IsPiGroup.subgroup {π : Set ℕ} (hG : IsPiGroup π G) (K : Subgroup G) :
    IsPiGroup π K :=
  hG.of_injective K.subtype Subtype.val_injective

theorem IsPiGroup.quotient {π : Set ℕ} (hG : IsPiGroup π G) (N : Subgroup G) [N.Normal] :
    IsPiGroup π (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

theorem isPiGroup_subsingleton (π : Set ℕ) [Subsingleton G] : IsPiGroup π G := by
  intro g
  rw [Subsingleton.elim g 1]
  refine ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩, fun p hp hdvd => ?_⟩
  rw [orderOf_one] at hdvd
  exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one

theorem isPiGroup_bot (π : Set ℕ) : IsPiGroup π (⊥ : Subgroup G) :=
  isPiGroup_subsingleton π

theorem IsPiGroup.of_normal_of_quotient {π : Set ℕ} {N : Subgroup G} [N.Normal]
    (hN : IsPiGroup π N) (hQ : IsPiGroup π (G ⧸ N)) : IsPiGroup π G := by
  intro g
  set m := orderOf ((QuotientGroup.mk' N) g)
  have hm_fin : IsOfFinOrder ((QuotientGroup.mk' N) g) := (hQ _).1
  have hm_pos : 0 < m := orderOf_pos_iff.mpr hm_fin
  have hgm_mem : g ^ m ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' N) (g ^ m) = 1
    rw [map_pow, pow_orderOf_eq_one]
  set x : N := ⟨g ^ m, hgm_mem⟩
  set k := orderOf x
  have hk_fin : IsOfFinOrder x := (hN x).1
  have hk_pos : 0 < k := orderOf_pos_iff.mpr hk_fin
  have hpow : g ^ (m * k) = 1 := by
    rw [pow_mul]
    have hx : x ^ k = 1 := pow_orderOf_eq_one x
    exact congrArg Subtype.val hx
  have hfin : IsOfFinOrder g :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m * k, Nat.mul_pos hm_pos hk_pos, hpow⟩
  refine ⟨hfin, fun p hp hdvd => ?_⟩
  have hdvd_mk : p ∣ m * k := hdvd.trans (orderOf_dvd_of_pow_eq_one hpow)
  rcases hp.dvd_mul.mp hdvd_mk with hpm | hpk
  · exact (hQ _).2 p hp hpm
  · exact (hN x).2 p hp hpk

theorem isPiGroup_singleton_iff_isPGroup {p : ℕ} (hp : p.Prime) :
    IsPiGroup {p} G ↔ IsPGroup p G := by
  have : Fact p.Prime := ⟨hp⟩
  rw [IsPGroup.iff_orderOf]
  constructor
  · intro h g
    obtain ⟨hfin, hprime⟩ := h g
    have hpos : 0 < orderOf g := orderOf_pos_iff.mpr hfin
    refine ⟨(orderOf g).factorization p, ?_⟩
    apply Nat.eq_of_factorization_eq hpos.ne' (pow_ne_zero _ hp.ne_zero)
    intro q
    by_cases hqp : q = p
    · subst hqp
      simp [hp.factorization_pow]
    · rw [hp.factorization_pow, Finsupp.single_eq_of_ne hqp]
      by_contra hne
      have hq_mem : q ∈ (orderOf g).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne),
          Nat.dvd_of_factorization_pos hne, hpos.ne'⟩
      have hq_eq : q = p := Set.mem_singleton_iff.mp
        (hprime q (Nat.prime_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hq_mem))
      exact hqp hq_eq
  · intro h g
    obtain ⟨k, hk⟩ := h g
    have hpos : 0 < orderOf g := by rw [hk]; exact pow_pos hp.pos k
    refine ⟨orderOf_pos_iff.mp hpos, fun q hq hdvd => ?_⟩
    rw [hk] at hdvd
    exact Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

theorem isPiGroup_iff_card [Finite G] {π : Set ℕ} :
    IsPiGroup π G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ π := by
  constructor
  · intro hG p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
    exact (hG g).2 p hp (hg ▸ dvd_refl p)
  · intro hG g
    exact ⟨isOfFinOrder_of_finite g, fun p hp hdvd => hG p hp (hdvd.trans (orderOf_dvd_natCard g))⟩

theorem IsPiGroup.prime_mem_of_dvd_card [Finite G] {π : Set ℕ} (hG : IsPiGroup π G)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) : p ∈ π :=
  isPiGroup_iff_card.mp hG p hp hdvd

theorem IsPiGroup.map {π : Set ℕ} {K : Subgroup G} (hK : IsPiGroup π K) (f : G →* H) :
    IsPiGroup π (K.map f) := by
  let g : K →* K.map f := f.subgroupMap K
  have hg : Function.Surjective g := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact hK.of_surjective g hg

theorem IsPiGroup.inf_left {π : Set ℕ} {K L : Subgroup G} (hK : IsPiGroup π K) :
    IsPiGroup π (K ⊓ L : Subgroup G) :=
  hK.of_injective (Subgroup.inclusion inf_le_left) (Subgroup.inclusion_injective _)

theorem IsPiGroup.inf_right {π : Set ℕ} {K L : Subgroup G} (hL : IsPiGroup π L) :
    IsPiGroup π (K ⊓ L : Subgroup G) :=
  hL.of_injective (Subgroup.inclusion inf_le_right) (Subgroup.inclusion_injective _)

theorem IsPiGroup.sup_of_normal {π : Set ℕ} {K N : Subgroup G} [N.Normal]
    (hK : IsPiGroup π K) (hN : IsPiGroup π N) : IsPiGroup π (K ⊔ N : Subgroup G) := by
  let N' : Subgroup (K ⊔ N : Subgroup G) := N.subgroupOf (K ⊔ N)
  have : N'.Normal := Subgroup.normal_subgroupOf
  have hN' : IsPiGroup π N' :=
    hN.of_mulEquiv (Subgroup.subgroupOfEquivOfLe (le_sup_right : N ≤ K ⊔ N)).symm
  have hQ : IsPiGroup π ((K ⊔ N : Subgroup G) ⧸ N') := by
    let φ : K →* (K ⊔ N : Subgroup G) ⧸ N' :=
      (QuotientGroup.mk' N').comp (Subgroup.inclusion le_sup_left)
    have hφ : Function.Surjective φ := by
      intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective N' q
      have hx' : x ∈ (K : Set G) * (N : Set G) := by
        rw [← Subgroup.mul_normal K N]
        exact hx
      obtain ⟨k, hk, n, hn, rfl⟩ := Set.mem_mul.mp hx'
      refine ⟨⟨k, hk⟩, ?_⟩
      change QuotientGroup.mk' N' ⟨k, Subgroup.mem_sup_left hk⟩ =
        QuotientGroup.mk' N' ⟨k * n, hx⟩
      simp only [QuotientGroup.mk'_apply]
      rw [QuotientGroup.eq]
      show (⟨k, Subgroup.mem_sup_left hk⟩ : (K ⊔ N : Subgroup G))⁻¹ * ⟨k * n, hx⟩ ∈ N'
      change k⁻¹ * (k * n) ∈ N
      simpa using hn
    exact hK.of_surjective φ hφ
  exact IsPiGroup.of_normal_of_quotient hN' hQ

theorem IsPiGroup.coprime_card_of_disjoint [Finite G] [Finite H] {π₁ π₂ : Set ℕ}
    (hG : IsPiGroup π₁ G) (hH : IsPiGroup π₂ H) (hdisj : Disjoint π₁ π₂) :
    Nat.Coprime (Nat.card G) (Nat.card H) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd (Nat.card G) (Nat.card H)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hdvdG : p ∣ Nat.card G := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hdvdH : p ∣ Nat.card H := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  exact Set.disjoint_left.mp hdisj (hG.prime_mem_of_dvd_card hp hdvdG)
    (hH.prime_mem_of_dvd_card hp hdvdH)

theorem IsPiGroup.inf_eq_bot_of_disjoint [Finite G] {π₁ π₂ : Set ℕ} {K L : Subgroup G}
    (hK : IsPiGroup π₁ K) (hL : IsPiGroup π₂ L) (hdisj : Disjoint π₁ π₂) :
    K ⊓ L = ⊥ := by
  have hcop := hK.coprime_card_of_disjoint hL hdisj
  have hdvdK : Nat.card (K ⊓ L : Subgroup G) ∣ Nat.card K :=
    Subgroup.card_dvd_of_le inf_le_left
  have hdvdL : Nat.card (K ⊓ L : Subgroup G) ∣ Nat.card L :=
    Subgroup.card_dvd_of_le inf_le_right
  have h1 : Nat.card (K ⊓ L : Subgroup G) = 1 :=
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvdK hdvdL)
  exact Subgroup.card_eq_one.mp h1

end IsPiGroup

section IsHallSubgroup

variable {G H : Type*} [Group G] [Group H]

/-- A subgroup `K` of `G` is a **Hall `π`-subgroup** (for a set of primes `π : Set ℕ`) if `K` is a
`π`-group of finite index whose index is not divisible by any prime in `π`. -/
def IsHallSubgroup (π : Set ℕ) (K : Subgroup G) : Prop :=
  IsPiGroup π K ∧ K.index ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ K.index → p ∉ π

theorem isHallSubgroup_iff [Finite G] {π : Set ℕ} {K : Subgroup G} :
    IsHallSubgroup π K ↔
      (∀ p : ℕ, p.Prime → p ∣ Nat.card K → p ∈ π) ∧
      (∀ p : ℕ, p.Prime → p ∣ K.index → p ∉ π) := by
  have hne : K.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  simp only [IsHallSubgroup, isPiGroup_iff_card, hne, ne_eq, not_false_eq_true, true_and]

theorem isHallSubgroup_top_of_isPiGroup [Finite G] {π : Set ℕ} (hG : IsPiGroup π G) :
    IsHallSubgroup π (⊤ : Subgroup G) := by
  refine ⟨hG.subgroup ⊤, Subgroup.FiniteIndex.index_ne_zero, fun p hp hdvd => ?_⟩
  rw [Subgroup.index_top] at hdvd
  exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one

theorem isHallSubgroup_top_univ [Finite G] :
    IsHallSubgroup (Set.univ : Set ℕ) (⊤ : Subgroup G) :=
  isHallSubgroup_top_of_isPiGroup (isPiGroup_iff_card.mpr fun _ _ _ => Set.mem_univ _)

theorem isHallSubgroup_top_of_not_dvd_card [Finite G] {p : ℕ} (hp : ¬ p ∣ Nat.card G) :
    IsHallSubgroup ({p}ᶜ : Set ℕ) (⊤ : Subgroup G) := by
  refine isHallSubgroup_top_of_isPiGroup (isPiGroup_iff_card.mpr fun q _ hq => ?_)
  intro hqp
  rw [Set.mem_singleton_iff.mp hqp] at hq
  exact hp hq

theorem IsHallSubgroup.coprime_card_index [Finite G] {π : Set ℕ} {K : Subgroup G}
    (hK : IsHallSubgroup π K) : Nat.Coprime (Nat.card K) K.index := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd (Nat.card K) K.index).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hdvd1 : p ∣ Nat.card K := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hdvd2 : p ∣ K.index := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  exact hK.2.2 p hp hdvd2 (hK.1.prime_mem_of_dvd_card hp hdvd1)

theorem IsHallSubgroup.factorization_card_of_mem [Finite G] {π : Set ℕ} {K : Subgroup G}
    (hK : IsHallSubgroup π K) {p : ℕ} (hmem : p ∈ π) :
    (Nat.card K).factorization p = (Nat.card G).factorization p := by
  by_cases hp : p.Prime
  · have hmul : Nat.card K * K.index = Nat.card G := Subgroup.card_mul_index K
    have hKpos : Nat.card K ≠ 0 := Nat.card_pos.ne'
    have hIpos : K.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have hfac : (Nat.card G).factorization p =
        (Nat.card K).factorization p + K.index.factorization p := by
      rw [← hmul, Nat.factorization_mul hKpos hIpos, Finsupp.add_apply]
    have h0 : K.index.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd => hK.2.2 p hp hdvd hmem
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

theorem IsHallSubgroup.factorization_card_of_not_mem [Finite G] {π : Set ℕ} {K : Subgroup G}
    (hK : IsHallSubgroup π K) {p : ℕ} (hmem : p ∉ π) :
    (Nat.card K).factorization p = 0 := by
  by_cases hp : p.Prime
  · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd => hmem (hK.1.prime_mem_of_dvd_card hp hdvd)
  · exact Nat.factorization_eq_zero_of_not_prime _ hp

theorem IsHallSubgroup.card_eq [Finite G] {π : Set ℕ} {K₁ K₂ : Subgroup G}
    (hK₁ : IsHallSubgroup π K₁) (hK₂ : IsHallSubgroup π K₂) :
    Nat.card K₁ = Nat.card K₂ := by
  apply Nat.eq_of_factorization_eq Nat.card_pos.ne' Nat.card_pos.ne'
  intro p
  by_cases hmem : p ∈ π
  · rw [hK₁.factorization_card_of_mem hmem, hK₂.factorization_card_of_mem hmem]
  · rw [hK₁.factorization_card_of_not_mem hmem, hK₂.factorization_card_of_not_mem hmem]

theorem IsHallSubgroup.index_eq [Finite G] {π : Set ℕ} {K₁ K₂ : Subgroup G}
    (hK₁ : IsHallSubgroup π K₁) (hK₂ : IsHallSubgroup π K₂) :
    K₁.index = K₂.index := by
  have h1 := Subgroup.card_mul_index K₁
  have h2 := Subgroup.card_mul_index K₂
  rw [hK₁.card_eq hK₂] at h1
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)

theorem isHallSubgroup_of_card_eq [Finite G] {π : Set ℕ} {K₁ K₂ : Subgroup G}
    (hK₁ : IsHallSubgroup π K₁) (hK₂ : IsPiGroup π K₂) (hcard : Nat.card K₂ = Nat.card K₁) :
    IsHallSubgroup π K₂ := by
  have hidx : K₂.index = K₁.index := by
    have h1 := Subgroup.card_mul_index K₁
    have h2 := Subgroup.card_mul_index K₂
    rw [hcard] at h2
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans h1.symm)
  exact ⟨hK₂, Subgroup.FiniteIndex.index_ne_zero, fun p hp hdvd => hK₁.2.2 p hp (hidx ▸ hdvd)⟩

theorem IsHallSubgroup.eq_of_le [Finite G] {π : Set ℕ} {K L : Subgroup G}
    (hK : IsHallSubgroup π K) (hL : IsPiGroup π L) (hle : K ≤ L) : K = L := by
  have hdvd : (K.subgroupOf L).index ∣ K.index := by
    have h1 : Nat.card K * (K.subgroupOf L).index = Nat.card L := by
      have := Subgroup.card_mul_index (K.subgroupOf L)
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at this
    have h2 : Nat.card L * L.index = Nat.card G := Subgroup.card_mul_index L
    have h3 : Nat.card K * K.index = Nat.card G := Subgroup.card_mul_index K
    refine ⟨L.index, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    nlinarith
  have hdvdL : (K.subgroupOf L).index ∣ Nat.card L := Subgroup.index_dvd_card (K.subgroupOf L)
  have hidx1 : (K.subgroupOf L).index = 1 := by
    by_contra hne
    set p := (K.subgroupOf L).index.minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hp_idx : p ∣ K.index := (Nat.minFac_dvd _).trans hdvd
    have hp_L : p ∣ Nat.card L := (Nat.minFac_dvd _).trans hdvdL
    exact hK.2.2 p hp hp_idx (hL.prime_mem_of_dvd_card hp hp_L)
  have htop : K.subgroupOf L = ⊤ := Subgroup.index_eq_one.mp hidx1
  refine le_antisymm hle fun x hx => ?_
  have : (⟨x, hx⟩ : L) ∈ K.subgroupOf L := htop ▸ Subgroup.mem_top _
  exact this

theorem exists_isHallSubgroup_iff_coprime [Finite G] {K : Subgroup G} :
    (∃ π : Set ℕ, IsHallSubgroup π K) ↔ Nat.Coprime (Nat.card K) K.index := by
  constructor
  · rintro ⟨π, hπ⟩
    exact hπ.coprime_card_index
  · intro hcop
    refine ⟨{p : ℕ | p.Prime ∧ p ∣ Nat.card K}, isHallSubgroup_iff.mpr ?_⟩
    refine ⟨fun p hp hdvd => ⟨hp, hdvd⟩, fun p hp hdvd hmem => ?_⟩
    have hp1 : p ∣ Nat.gcd (Nat.card K) K.index := Nat.dvd_gcd hmem.2 hdvd
    rw [hcop.gcd_eq_one] at hp1
    exact hp.ne_one (Nat.dvd_one.mp hp1)

theorem isHallSubgroup_singleton_iff_exists_sylow [Finite G] {p : ℕ} [hp : Fact p.Prime]
    {K : Subgroup G} :
    IsHallSubgroup {p} K ↔ ∃ P : Sylow p G, (P : Subgroup G) = K := by
  constructor
  · intro hK
    have hP : IsPGroup p K := (isPiGroup_singleton_iff_isPGroup hp.out).mp hK.1
    refine ⟨⟨K, hP, fun {L} hL hKL => ?_⟩, rfl⟩
    have hLpi : IsPiGroup {p} L := (isPiGroup_singleton_iff_isPGroup hp.out).mpr hL
    exact (hK.eq_of_le hLpi hKL).symm
  · rintro ⟨P, rfl⟩
    refine ⟨(isPiGroup_singleton_iff_isPGroup hp.out).mpr P.isPGroup',
      Subgroup.FiniteIndex.index_ne_zero, fun q hq hdvd hmem => ?_⟩
    rw [Set.mem_singleton_iff.mp hmem] at hdvd
    exact P.not_dvd_index hdvd

theorem IsHallSubgroup.map_mulEquiv {π : Set ℕ} {K : Subgroup G} (hK : IsHallSubgroup π K)
    (e : G ≃* H) : IsHallSubgroup π (K.map e.toMonoidHom) := by
  have hcomap : K.map e.toMonoidHom = K.comap e.symm.toMonoidHom := by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  have hidx : (K.map e.toMonoidHom).index = K.index := by
    rw [hcomap, Subgroup.index_comap_of_surjective _ e.symm.surjective]
  refine ⟨hK.1.map e.toMonoidHom, hidx ▸ hK.2.1, fun p hp hdvd => hK.2.2 p hp (hidx ▸ hdvd)⟩

theorem IsHallSubgroup.conj {π : Set ℕ} {K : Subgroup G} (hK : IsHallSubgroup π K) (g : G) :
    IsHallSubgroup π (MulAut.conj g • K) := by
  rw [Subgroup.pointwise_smul_def]
  exact hK.map_mulEquiv (MulAut.conj g)

theorem IsHallSubgroup.subgroupOf_le [Finite G] {π : Set ℕ} {K M : Subgroup G}
    (hK : IsHallSubgroup π K) (hle : K ≤ M) :
    IsHallSubgroup π (K.subgroupOf M) := by
  have hcard : Nat.card (K.subgroupOf M) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have hidx_dvd : (K.subgroupOf M).index ∣ K.index := by
    have h1 := Subgroup.card_mul_index (K.subgroupOf M)
    have h2 := Subgroup.card_mul_index M
    have h3 := Subgroup.card_mul_index K
    rw [hcard] at h1
    refine ⟨M.index, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    nlinarith
  exact isHallSubgroup_iff.mpr
    ⟨fun p hp hdvd => hK.1.prime_mem_of_dvd_card hp (hcard ▸ hdvd),
      fun p hp hdvd => hK.2.2 p hp (hdvd.trans hidx_dvd)⟩

theorem IsHallSubgroup.le_of_normal_isPiGroup [Finite G] {π : Set ℕ} {K N : Subgroup G}
    [N.Normal] (hK : IsHallSubgroup π K) (hN : IsPiGroup π N) : N ≤ K := by
  have hsup : IsPiGroup π (K ⊔ N : Subgroup G) := hK.1.sup_of_normal hN
  have heq : K = K ⊔ N := hK.eq_of_le hsup le_sup_left
  exact le_sup_right.trans heq.symm.le

theorem IsHallSubgroup.subgroupOf_normal [Finite G] {π : Set ℕ} {K N : Subgroup G} [N.Normal]
    (hK : IsHallSubgroup π K) : IsHallSubgroup π (K.subgroupOf N) := by
  have heq_inf : Nat.card (K.subgroupOf N) = Nat.card (K ⊓ N : Subgroup G) := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨x, hxN⟩, hxK⟩ => ⟨x, hxK, hxN⟩
        invFun := fun ⟨x, hxK, hxN⟩ => ⟨⟨x, hxN⟩, hxK⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hpi : IsPiGroup π (K.subgroupOf N) :=
    isPiGroup_iff_card.mpr fun p hp hdvd =>
      (hK.1.inf_left (L := N)).prime_mem_of_dvd_card hp (heq_inf ▸ hdvd)
  have hidx_dvd : (K.subgroupOf N).index ∣ K.index := by
    have heq_idx : (K.subgroupOf N).index = (K.subgroupOf (K ⊔ N)).index := by
      have hcard_inf : Nat.card (K.subgroupOf N) * Nat.card (K ⊔ N : Subgroup G) =
          Nat.card K * Nat.card N := by
        let e := QuotientGroup.quotientInfEquivProdNormalQuotient K N
        have he_card : Nat.card (K ⧸ (N.subgroupOf K)) =
            Nat.card ((K ⊔ N : Subgroup G) ⧸ (N.subgroupOf (K ⊔ N))) :=
          Nat.card_congr e.toEquiv
        have h1 : Nat.card (N.subgroupOf K) * Nat.card (K ⧸ N.subgroupOf K) = Nat.card K := by
          rw [← Subgroup.index_eq_card]
          exact Subgroup.card_mul_index (N.subgroupOf K)
        have h2 : Nat.card (N.subgroupOf (K ⊔ N)) *
            Nat.card ((K ⊔ N : Subgroup G) ⧸ N.subgroupOf (K ⊔ N)) =
              Nat.card (K ⊔ N : Subgroup G) := by
          rw [← Subgroup.index_eq_card]
          exact Subgroup.card_mul_index (N.subgroupOf (K ⊔ N))
        have hNK_eq : Nat.card (K.subgroupOf N) = Nat.card (N.subgroupOf K) := by
          refine Nat.card_congr
            { toFun := fun ⟨⟨x, hxN⟩, hxK⟩ => ⟨⟨x, hxK⟩, hxN⟩
              invFun := fun ⟨⟨x, hxK⟩, hxN⟩ => ⟨⟨x, hxN⟩, hxK⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hN_eq : Nat.card (N.subgroupOf (K ⊔ N)) = Nat.card N :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
        rw [hN_eq, ← he_card] at h2
        nlinarith [h1, h2, hNK_eq]
      have h1 := Subgroup.card_mul_index (K.subgroupOf N)
      have h2 := Subgroup.card_mul_index (K.subgroupOf (K ⊔ N))
      have hcardK : Nat.card (K.subgroupOf (K ⊔ N)) = Nat.card K :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv
      rw [hcardK] at h2
      have hpos : 0 < Nat.card K * Nat.card (K.subgroupOf N) :=
        Nat.mul_pos Nat.card_pos Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_left hpos
      nlinarith
    rw [heq_idx]
    have h1 := Subgroup.card_mul_index (K.subgroupOf (K ⊔ N))
    have h2 := Subgroup.card_mul_index (K ⊔ N)
    have h3 := Subgroup.card_mul_index K
    have hcardK : Nat.card (K.subgroupOf (K ⊔ N)) = Nat.card K :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv
    rw [hcardK] at h1
    refine ⟨(K ⊔ N).index, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    nlinarith
  exact ⟨hpi, Subgroup.FiniteIndex.index_ne_zero, fun p hp hdvd => hK.2.2 p hp (hdvd.trans hidx_dvd)⟩

theorem IsHallSubgroup.map_quotientMk [Finite G] {π : Set ℕ} {K N : Subgroup G} [N.Normal]
    (hK : IsHallSubgroup π K) : IsHallSubgroup π (K.map (QuotientGroup.mk' N)) := by
  have hpi : IsPiGroup π (K.map (QuotientGroup.mk' N)) := hK.1.map (QuotientGroup.mk' N)
  have hcomap : (K.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = K ⊔ N := by
    ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_map, QuotientGroup.mk'_apply]
    constructor
    · rintro ⟨k, hk, hkx⟩
      have hmem : k⁻¹ * x ∈ N := QuotientGroup.eq.mp hkx
      have : x = k * (k⁻¹ * x) := by group
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right hmem)
    · intro hx
      have hx' : x ∈ (K : Set G) * (N : Set G) := by
        rw [← Subgroup.mul_normal K N]
        exact hx
      obtain ⟨k, hk, n, hn, rfl⟩ := Set.mem_mul.mp hx'
      refine ⟨k, hk, ?_⟩
      rw [QuotientGroup.eq]
      simpa using hn
  have hidx_eq : (K.map (QuotientGroup.mk' N)).index = (K ⊔ N).index := by
    rw [← hcomap, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
  have hidx_dvd : (K ⊔ N).index ∣ K.index := Subgroup.index_dvd_of_le le_sup_left
  refine ⟨hpi, Subgroup.FiniteIndex.index_ne_zero, fun p hp hdvd => ?_⟩
  rw [hidx_eq] at hdvd
  exact hK.2.2 p hp (hdvd.trans hidx_dvd)

theorem IsHallSubgroup.comap_quotientMk_of_isPiGroup [Finite G] {π : Set ℕ} {N : Subgroup G}
    [N.Normal] (hN : IsPiGroup π N) {Hbar : Subgroup (G ⧸ N)} (hHbar : IsHallSubgroup π Hbar) :
    IsHallSubgroup π (Hbar.comap (QuotientGroup.mk' N)) := by
  set H := Hbar.comap (QuotientGroup.mk' N)
  have hN_le : N ≤ H := by
    intro n hn
    change (QuotientGroup.mk' N) n ∈ Hbar
    have h1 : (QuotientGroup.mk' N) n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [h1]
    exact Hbar.one_mem
  have hidx : H.index = Hbar.index :=
    Subgroup.index_comap_of_surjective Hbar (QuotientGroup.mk'_surjective N)
  have hpi : IsPiGroup π H := by
    let N' : Subgroup H := N.subgroupOf H
    have : N'.Normal := Subgroup.normal_subgroupOf
    have hN' : IsPiGroup π N' :=
      hN.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hN_le).symm
    let φ : H →* Hbar :=
      { toFun := fun x => ⟨(QuotientGroup.mk' N) x.1, x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
    have hker : φ.ker = N' := by
      ext ⟨x, hx⟩
      simp [φ, N', MonoidHom.mem_ker, Subtype.ext_iff, QuotientGroup.eq_one_iff,
        Subgroup.mem_subgroupOf]
    have hQ : IsPiGroup π (H ⧸ N') := by
      have hsurj : Function.Surjective φ := by
        rintro ⟨q, hq⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
        exact ⟨⟨x, hq⟩, rfl⟩
      let e : (H ⧸ N') ≃* Hbar :=
        (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
      exact hHbar.1.of_mulEquiv e.symm
    exact IsPiGroup.of_normal_of_quotient hN' hQ
  exact ⟨hpi, Subgroup.FiniteIndex.index_ne_zero, fun p hp hdvd => hHbar.2.2 p hp (hidx ▸ hdvd)⟩

theorem IsHallSubgroup.map_subtype_of_isHallSubgroup [Finite G] {π₁ π₂ : Set ℕ} {M : Subgroup G}
    (hM : IsHallSubgroup π₂ M) (hπ : π₁ ⊆ π₂) {K : Subgroup M} (hK : IsHallSubgroup π₁ K) :
    IsHallSubgroup π₁ (K.map M.subtype) := by
  have hpi : IsPiGroup π₁ (K.map M.subtype) := hK.1.map M.subtype
  have hcard : Nat.card (K.map M.subtype) = Nat.card K :=
    Nat.card_congr (Subgroup.equivMapOfInjective K M.subtype Subtype.val_injective).symm.toEquiv
  have hidx : (K.map M.subtype).index = K.index * M.index := by
    have h1 := Subgroup.card_mul_index (K.map M.subtype)
    have h2 := Subgroup.card_mul_index K
    have h3 := Subgroup.card_mul_index M
    rw [hcard] at h1
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    nlinarith
  refine ⟨hpi, Subgroup.FiniteIndex.index_ne_zero, fun p hp hdvd => ?_⟩
  rw [hidx] at hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact hK.2.2 p hp h1
  · exact fun hp1 => hM.2.2 p hp h2 (hπ hp1)

end IsHallSubgroup

section ProductAndIntersection

variable {G : Type*} [Group G]

/-- Product-intersection cardinality formula for any two subgroups `H` and `K` of a finite group:
`|H * K| * |H ∩ K| = |H| * |K|`. -/
theorem card_mul_card_inf [Finite G] (H K : Subgroup G) :
    Nat.card ((H : Set G) * (K : Set G)) * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  classical
  have : Fintype G := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card]
  let f : H × K → ((H : Set G) * (K : Set G) : Set G) := fun p =>
    ⟨p.1.1 * p.2.1, Set.mul_mem_mul p.1.2 p.2.2⟩
  have hfiber : ∀ y : ((H : Set G) * (K : Set G) : Set G),
      Fintype.card {p : H × K // f p = y} = Fintype.card (H ⊓ K : Subgroup G) := by
    rintro ⟨g, hg⟩
    obtain ⟨h₀, hh₀, k₀, hk₀, rfl⟩ := Set.mem_mul.mp hg
    refine Fintype.card_congr
      { toFun := fun ⟨⟨h, k⟩, hEq⟩ =>
          ⟨h₀⁻¹ * h.1, by
            have h1 : h.1 * k.1 = h₀ * k₀ := congrArg Subtype.val hEq
            have h2 : h₀⁻¹ * h.1 = k₀ * k.1⁻¹ := by
              rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h1, mul_inv_cancel_right]
            exact ⟨H.mul_mem (H.inv_mem hh₀) h.2, h2 ▸ K.mul_mem hk₀ (K.inv_mem k.2)⟩⟩
        invFun := fun ⟨x, hxH, hxK⟩ =>
          ⟨(⟨h₀ * x, H.mul_mem hh₀ hxH⟩, ⟨x⁻¹ * k₀, K.mul_mem (K.inv_mem hxK) hk₀⟩),
            Subtype.ext (show (h₀ * x) * (x⁻¹ * k₀) = h₀ * k₀ by group)⟩
        left_inv := by
          rintro ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩, hEq⟩
          have h1 : h * k = h₀ * k₀ := congrArg Subtype.val hEq
          ext
          · simp [mul_inv_cancel_left]
          · simp only [mul_inv_rev, inv_inv]
            rw [mul_assoc, ← h1, inv_mul_cancel_left]
        right_inv := by
          rintro ⟨x, hx⟩
          ext
          simp }
  have hsum := Fintype.card_sigma (α := fun y : ((H : Set G) * (K : Set G) : Set G) =>
    {p : H × K // f p = y})
  have hequiv : (Σ y : ((H : Set G) * (K : Set G) : Set G), {p : H × K // f p = y}) ≃ H × K :=
    Equiv.sigmaFiberEquiv f
  rw [Fintype.card_congr hequiv, Fintype.card_prod] at hsum
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  exact hsum.symm

/-- If two subgroups `H` and `K` of a finite group `G` have coprime indices, then `H * K = G`. -/
theorem mul_eq_univ_of_coprime_index [Finite G] {H K : Subgroup G}
    (hcop : Nat.Coprime H.index K.index) :
    (H : Set G) * (K : Set G) = Set.univ := by
  have hdvdH : H.index ∣ (H ⊓ K).index := Subgroup.index_dvd_of_le inf_le_left
  have hdvdK : K.index ∣ (H ⊓ K).index := Subgroup.index_dvd_of_le inf_le_right
  have hdvd : H.index * K.index ∣ (H ⊓ K).index := hcop.mul_dvd_of_dvd_of_dvd hdvdH hdvdK
  have hle_mul : Nat.card ((H : Set G) * (K : Set G)) ≤ Nat.card G := by
    classical
    have : Fintype G := Fintype.ofFinite G
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have hformula := card_mul_card_inf H K
  have hH := Subgroup.card_mul_index H
  have hK := Subgroup.card_mul_index K
  have hHK := Subgroup.card_mul_index (H ⊓ K)
  have hle_idx : (H ⊓ K).index ≤ H.index * K.index := by
    have hpos : 0 < Nat.card H * Nat.card K := Nat.mul_pos Nat.card_pos Nat.card_pos
    apply Nat.le_of_mul_le_mul_left _ hpos
    have h1 : Nat.card H * Nat.card K * (H ⊓ K).index =
        Nat.card ((H : Set G) * (K : Set G)) * Nat.card G := by
      calc
        Nat.card H * Nat.card K * (H ⊓ K).index
            = Nat.card ((H : Set G) * (K : Set G)) *
                (Nat.card (H ⊓ K : Subgroup G) * (H ⊓ K).index) := by
              rw [← hformula]; ring
        _ = Nat.card ((H : Set G) * (K : Set G)) * Nat.card G := by rw [hHK]
    have h2 : Nat.card H * Nat.card K * (H.index * K.index) = Nat.card G * Nat.card G := by
      calc
        Nat.card H * Nat.card K * (H.index * K.index)
            = (Nat.card H * H.index) * (Nat.card K * K.index) := by ring
        _ = Nat.card G * Nat.card G := by rw [hH, hK]
    rw [h1, h2]
    exact Nat.mul_le_mul_right _ hle_mul
  have heq_idx : (H ⊓ K).index = H.index * K.index :=
    le_antisymm hle_idx (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hdvd)
  have hcard_eq : Nat.card ((H : Set G) * (K : Set G)) = Nat.card G := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G))
    have h1 : Nat.card ((H : Set G) * (K : Set G)) * Nat.card G =
        Nat.card H * Nat.card K * (H ⊓ K).index := by
      calc
        Nat.card ((H : Set G) * (K : Set G)) * Nat.card G
            = Nat.card ((H : Set G) * (K : Set G)) *
                (Nat.card (H ⊓ K : Subgroup G) * (H ⊓ K).index) := by rw [hHK]
        _ = Nat.card H * Nat.card K * (H ⊓ K).index := by rw [← mul_assoc, hformula]
    rw [h1, heq_idx]
    calc
      Nat.card H * Nat.card K * (H.index * K.index)
          = (Nat.card H * H.index) * (Nat.card K * K.index) := by ring
      _ = Nat.card G * Nat.card G := by rw [hH, hK]
  rw [Nat.card_coe_set_eq] at hcard_eq
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ, hcard_eq])

/-- If two subgroups `H` and `K` of a finite group `G` have coprime indices, then
`(H ⊓ K).index = H.index * K.index`. -/
theorem index_inf_of_coprime_index [Finite G] {H K : Subgroup G}
    (hcop : Nat.Coprime H.index K.index) :
    (H ⊓ K).index = H.index * K.index := by
  have hmul := mul_eq_univ_of_coprime_index hcop
  have hformula := card_mul_card_inf H K
  rw [hmul, Nat.card_coe_set_eq, Set.ncard_univ] at hformula
  have hH := Subgroup.card_mul_index H
  have hK := Subgroup.card_mul_index K
  have hHK := Subgroup.card_mul_index (H ⊓ K)
  have hpos : 0 < Nat.card H * Nat.card K := Nat.mul_pos Nat.card_pos Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    Nat.card H * Nat.card K * (H ⊓ K).index
        = Nat.card G * (Nat.card (H ⊓ K : Subgroup G) * (H ⊓ K).index) := by
          rw [← hformula]; ring
    _ = Nat.card G * Nat.card G := by rw [hHK]
    _ = (Nat.card H * H.index) * (Nat.card K * K.index) := by rw [hH, hK]
    _ = Nat.card H * Nat.card K * (H.index * K.index) := by ring

theorem IsHallSubgroup.coprime_index_of_union [Finite G] {π₁ π₂ : Set ℕ} {H₁ H₂ : Subgroup G}
    (h₁ : IsHallSubgroup π₁ H₁) (h₂ : IsHallSubgroup π₂ H₂)
    (hunion : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ π₁ ∪ π₂) :
    Nat.Coprime H₁.index H₂.index := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd H₁.index H₂.index).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hdvd1 : p ∣ H₁.index := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hdvd2 : p ∣ H₂.index := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hdvdG : p ∣ Nat.card G := hdvd1.trans (Subgroup.index_dvd_card H₁)
  rcases hunion p hp hdvdG with hmem1 | hmem2
  · exact h₁.2.2 p hp hdvd1 hmem1
  · exact h₂.2.2 p hp hdvd2 hmem2

theorem IsHallSubgroup.mul_eq_univ_of_union [Finite G] {π₁ π₂ : Set ℕ} {H₁ H₂ : Subgroup G}
    (h₁ : IsHallSubgroup π₁ H₁) (h₂ : IsHallSubgroup π₂ H₂)
    (hunion : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ π₁ ∪ π₂) :
    (H₁ : Set G) * (H₂ : Set G) = Set.univ :=
  mul_eq_univ_of_coprime_index (h₁.coprime_index_of_union h₂ hunion)

theorem IsHallSubgroup.inf_of_union [Finite G] {π₁ π₂ : Set ℕ} {H₁ H₂ : Subgroup G}
    (h₁ : IsHallSubgroup π₁ H₁) (h₂ : IsHallSubgroup π₂ H₂)
    (hunion : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ π₁ ∪ π₂) :
    IsHallSubgroup (π₁ ∩ π₂) (H₁ ⊓ H₂) := by
  have hcop := h₁.coprime_index_of_union h₂ hunion
  have hidx := index_inf_of_coprime_index hcop
  refine ⟨isPiGroup_iff_card.mpr fun p hp hdvd => ?_, Subgroup.FiniteIndex.index_ne_zero,
    fun p hp hdvd => ?_⟩
  · exact ⟨h₁.1.prime_mem_of_dvd_card hp (hdvd.trans (Subgroup.card_dvd_of_le inf_le_left)),
      h₂.1.prime_mem_of_dvd_card hp (hdvd.trans (Subgroup.card_dvd_of_le inf_le_right))⟩
  · rw [hidx] at hdvd
    rintro ⟨hp1, hp2⟩
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact h₁.2.2 p hp h hp1
    · exact h₂.2.2 p hp h hp2

theorem IsHallSubgroup.subgroupOf_of_union [Finite G] {π₁ π₂ : Set ℕ} {H₁ H₂ : Subgroup G}
    (h₁ : IsHallSubgroup π₁ H₁) (h₂ : IsHallSubgroup π₂ H₂)
    (hunion : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ π₁ ∪ π₂) :
    IsHallSubgroup π₁ (H₁.subgroupOf H₂) := by
  have hcop := h₁.coprime_index_of_union h₂ hunion
  have hidx_inf := index_inf_of_coprime_index hcop
  have hcard : Nat.card (H₁.subgroupOf H₂) = Nat.card (H₁ ⊓ H₂ : Subgroup G) := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨x, hx₂⟩, hx₁⟩ => ⟨x, hx₁, hx₂⟩
        invFun := fun ⟨x, hx₁, hx₂⟩ => ⟨⟨x, hx₂⟩, hx₁⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hidx_eq : (H₁.subgroupOf H₂).index = H₁.index := by
    have h1 := Subgroup.card_mul_index (H₁.subgroupOf H₂)
    have h2 := Subgroup.card_mul_index H₂
    have h3 := Subgroup.card_mul_index (H₁ ⊓ H₂)
    rw [hcard] at h1
    have hpos : 0 < Nat.card (H₁ ⊓ H₂ : Subgroup G) * H₂.index :=
      Nat.mul_pos Nat.card_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      Nat.card (H₁ ⊓ H₂ : Subgroup G) * H₂.index * (H₁.subgroupOf H₂).index
          = (Nat.card (H₁ ⊓ H₂ : Subgroup G) * (H₁.subgroupOf H₂).index) * H₂.index := by ring
      _ = Nat.card H₂ * H₂.index := by rw [h1]
      _ = Nat.card G := h2
      _ = Nat.card (H₁ ⊓ H₂ : Subgroup G) * (H₁ ⊓ H₂).index := h3.symm
      _ = Nat.card (H₁ ⊓ H₂ : Subgroup G) * (H₁.index * H₂.index) := by rw [hidx_inf]
      _ = Nat.card (H₁ ⊓ H₂ : Subgroup G) * H₂.index * H₁.index := by ring
  refine ⟨isPiGroup_iff_card.mpr fun p hp hdvd => ?_, Subgroup.FiniteIndex.index_ne_zero,
    fun p hp hdvd => ?_⟩
  · rw [hcard] at hdvd
    exact h₁.1.prime_mem_of_dvd_card hp (hdvd.trans (Subgroup.card_dvd_of_le inf_le_left))
  · rw [hidx_eq] at hdvd
    exact h₁.2.2 p hp hdvd

end ProductAndIntersection

section MinimalNormalSolvable

variable {G : Type*} [Group G]

/-- Every nontrivial finite solvable group has a minimal normal subgroup `N` which is an elementary
abelian `p`-group for some prime `p` (in particular, `N.Normal`, `N ≠ ⊥`, `IsPGroup p N`, and
`IsMulCommutative N`). -/
theorem exists_minimal_normal_isPGroup_of_isSolvable [Finite G] [Group.IsSolvable G]
    [Nontrivial G] :
    ∃ (p : ℕ) (N : Subgroup G), p.Prime ∧ N.Normal ∧ N ≠ ⊥ ∧ IsPGroup p N ∧
      IsMulCommutative N ∧ (∀ x : N, x ^ p = 1) ∧
      (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) := by
  classical
  have htop_ne : (⊤ : Subgroup G) ≠ ⊥ := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    intro h
    exact hg (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top g))
  have hex : ∃ n : ℕ, ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = n :=
    ⟨Nat.card (⊤ : Subgroup G), ⊤, inferInstance, htop_ne, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨N, hN_norm, hN_ne, hN_card⟩ := Nat.find_spec hex
  have : N.Normal := hN_norm
  have hmin : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N := by
    intro K hK_norm hK_le
    by_cases hK_bot : K = ⊥
    · exact Or.inl hK_bot
    · right
      have hle1 : n₀ ≤ Nat.card K := Nat.find_min' hex ⟨K, hK_norm, hK_bot, rfl⟩
      have hle2 : Nat.card K ≤ Nat.card N :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hK_le)
      have hcard_eq : Nat.card K = Nat.card N := le_antisymm hle2 (hN_card ▸ hle1)
      have hsub_eq : K.subgroupOf N = ⊤ := by
        rw [← Subgroup.index_eq_one]
        have hmul := Subgroup.card_mul_index (K.subgroupOf N)
        have hc : Nat.card (K.subgroupOf N) = Nat.card K :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK_le).toEquiv
        rw [hc, hcard_eq] at hmul
        exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := N)) (by simpa using hmul)
      refine le_antisymm hK_le fun x hx => ?_
      have : (⟨x, hx⟩ : N) ∈ K.subgroupOf N := hsub_eq ▸ Subgroup.mem_top _
      exact this
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN_ne
  have hcomm_lt : commutator N < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial N
  have hchar_normal : ∀ (M : Subgroup N), M.Characteristic → (M.map N.subtype).Normal := by
    intro M hM
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨x, hxM, rfl⟩ := hn
    refine ⟨MulAut.conjNormal g x, ?_, rfl⟩
    have hle : M.comap (MulAut.conjNormal g).symm.toMonoidHom ≤ M := (hM.fixed _).le
    have hmap : (MulAut.conjNormal g) x ∈ M.comap (MulAut.conjNormal g).symm.toMonoidHom := by
      simpa using hxM
    exact hle hmap
  have hcomm_norm : ((commutator N).map N.subtype).Normal :=
    hchar_normal (commutator N) inferInstance
  have hcomm_le : (commutator N).map N.subtype ≤ N := Subgroup.map_subtype_le _
  have hcomm_bot : (commutator N).map N.subtype = ⊥ := by
    rcases hmin _ hcomm_norm hcomm_le with h | h
    · exact h
    · exfalso
      have : commutator N = ⊤ := by
        apply Subgroup.map_injective N.subtype_injective
        rw [h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      exact hcomm_lt.ne this
  have hcomm_eq_bot : commutator N = ⊥ := by
    apply Subgroup.map_injective N.subtype_injective
    rwa [Subgroup.map_bot]
  have hcomm : ∀ x y : N, x * y = y * x := by
    intro x y
    have hmem : ⁅x, y⁆ ∈ commutator N :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [hcomm_eq_bot, Subgroup.mem_bot, commutatorElement_def] at hmem
    calc
      x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hmem]
      _ = y * x := one_mul _
  have : IsMulCommutative N := ⟨⟨hcomm⟩⟩
  have hcard_gt : 1 < Nat.card N := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  set p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime hcard_gt.ne'
  have : Fact p.Prime := ⟨hp⟩
  let powHom : N →* N :=
    { toFun := fun x => x ^ p
      map_one' := one_pow p
      map_mul' := fun x y => Commute.mul_pow (hcomm x y) p }
  let K : Subgroup N := powHom.ker
  have hK_char : K.Characteristic := by
    refine Subgroup.characteristic_iff_comap_le.mpr fun e x hx => ?_
    change x ^ p = 1
    apply e.injective
    rw [map_pow, map_one]
    exact hx
  have hK_norm : (K.map N.subtype).Normal := hchar_normal K hK_char
  have hK_le : K.map N.subtype ≤ N := Subgroup.map_subtype_le _
  have hK_ne_bot : K.map N.subtype ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p (Nat.minFac_dvd (Nat.card N))
    intro hbot
    have hxK : x ∈ K := by
      change x ^ p = 1
      rw [← hx, pow_orderOf_eq_one]
    have hx_mem : (x : G) ∈ K.map N.subtype := ⟨x, hxK, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hx_mem
    have hx1 : x = 1 := Subtype.ext hx_mem
    rw [hx1, orderOf_one] at hx
    exact hp.ne_one hx.symm
  have hK_eq_N : K.map N.subtype = N :=
    (hmin _ hK_norm hK_le).resolve_left hK_ne_bot
  have hpow_one : ∀ x : N, x ^ p = 1 := by
    intro x
    have hx_mem : (x : G) ∈ K.map N.subtype := hK_eq_N.symm ▸ x.2
    obtain ⟨y, hyK, hyx⟩ := hx_mem
    have hy_eq : y = x := Subtype.ext hyx
    exact hy_eq ▸ hyK
  have hPGroup : IsPGroup p N := fun x => ⟨1, by simpa using hpow_one x⟩
  exact ⟨p, N, hp, hN_norm, hN_ne, hPGroup, inferInstance, hpow_one, hmin⟩

end MinimalNormalSolvable

end TruthMines.Core.GroupTheory.HallSubgroups
