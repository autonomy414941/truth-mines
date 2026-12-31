/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import TruthMines.Core.GroupTheory.HallSubgroups.Basic
public import TruthMines.Core.GroupTheory.HallSubgroups.HallTheorem

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import TruthMines.Core.RepresentationTheory.Burnside.BurnsidePaQb

/-!
# Sylow Bases and Hall's Converse Solvability Criterion

This file proves Philip Hall's 1937 theorems on Sylow bases and the converse characterization of
finite solvable groups by Sylow complements (P. Hall, *A characteristic property of soluble
groups*, J. London Math. Soc. 12 (1937), 198–200; D. J. S. Robinson, *A Course in the Theory of
Groups*, 2nd ed., GTM 80, §9.1 Theorem 9.1.8 & §9.2; I. M. Isaacs, *Finite Group Theory*, GSM 92,
Ch. 3 Theorems 3.14 & 3.20).

## Main results

- `isHallSubgroup_finset_inf_complements`: intersecting a finite collection of Sylow
  `q`-complements (Hall `{q}ᶜ`-subgroups) for `q ∈ T` produces a Hall `(T : Set ℕ)ᶜ`-subgroup.
- `exists_sylowBasis_of_forall_exists_sylowComplement` and `exists_sylowBasis_of_isSolvable`:
  every finite solvable group (indeed any finite group possessing a Sylow `p`-complement for every
  prime `p ∣ Nat.card G`) admits a **Sylow basis**, i.e., a family `P : (p : ℕ) → [Fact p.Prime] →
  Sylow p G` of pairwise permutable Sylow `p`-subgroups (`(P p : Set G) * (P q : Set G) =
  (P q : Set G) * (P p : Set G)`) such that for every set of primes `π`, the join
  `⨆ (p ∈ π), P p` is a Hall `π`-subgroup of `G`.
- `isSolvable_of_forall_exists_sylowComplement`: **Hall's Converse Theorem** (using Burnside's
  `p ^ a * q ^ b` theorem `TruthMines.Core.RepresentationTheory.Burnside.isSolvable_of_card_eq_prime_pow_mul_prime_pow`
  for the ≤ 2 primes base case, and Hall's containment theorem + normal closure for ≥ 3 primes).
- `isSolvable_iff_forall_exists_sylowComplement`,
  `isSolvable_iff_forall_prime_exists_sylowComplement`, and
  `isSolvable_iff_forall_exists_isHallSubgroup`: complete Hall characterizations of solvability
  for finite groups.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace TruthMines.Core.GroupTheory.HallSubgroups

section SylowComplementIntersections

variable {G : Type*} [Group G]

/-- Two sets of primes that agree on all prime divisors of `Nat.card G` define the same Hall
subgroups of a finite group `G`. -/
theorem IsHallSubgroup.of_iff_on_prime_dvd_card [Finite G] {π₁ π₂ : Set ℕ} {H : Subgroup G}
    (hH : IsHallSubgroup π₁ H)
    (hiff : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → (p ∈ π₁ ↔ p ∈ π₂)) :
    IsHallSubgroup π₂ H := by
  refine isHallSubgroup_iff.mpr ⟨fun p hp hdvd => ?_, fun p hp hdvd => ?_⟩
  · have hdvdG : p ∣ Nat.card G := hdvd.trans (Subgroup.card_subgroup_dvd_card H)
    exact (hiff p hp hdvdG).mp (hH.1.prime_mem_of_dvd_card hp hdvd)
  · have hdvdG : p ∣ Nat.card G := hdvd.trans (Subgroup.index_dvd_card H)
    exact mt (hiff p hp hdvdG).mpr (hH.2.2 p hp hdvd)

/-- The intersection of Sylow `q`-complements over a finite set `T : Finset ℕ` is a Hall
`(T : Set ℕ)ᶜ`-subgroup. -/
theorem isHallSubgroup_finset_inf_complements [Finite G] (T : Finset ℕ) (C : ℕ → Subgroup G)
    (hC : ∀ q ∈ T, IsHallSubgroup ({q}ᶜ : Set ℕ) (C q)) :
    IsHallSubgroup ((T : Set ℕ)ᶜ) (T.inf C) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa only [Finset.coe_empty, Set.compl_empty, Finset.inf_empty] using
      isHallSubgroup_top_univ (G := G)
  | @insert a s ha ih =>
    rw [Finset.inf_insert]
    have hCa : IsHallSubgroup ({a}ᶜ : Set ℕ) (C a) := hC a (Finset.mem_insert_self a s)
    have hCs : IsHallSubgroup ((s : Set ℕ)ᶜ) (s.inf C) :=
      ih fun q hq => hC q (Finset.mem_insert_of_mem hq)
    have hunion : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ ({a}ᶜ : Set ℕ) ∪ (s : Set ℕ)ᶜ := by
      intro p _ _
      by_cases hpa : p = a
      · right
        subst hpa
        simpa using ha
      · left
        exact hpa
    have hinf := hCa.inf_of_union hCs hunion
    have hset : ({a}ᶜ : Set ℕ) ∩ (s : Set ℕ)ᶜ = ((insert a s : Finset ℕ) : Set ℕ)ᶜ := by
      ext p
      simp [not_or]
    rwa [hset] at hinf

/-- If a finite group `G` has a Sylow `p`-complement for every prime `p ∣ Nat.card G`, then `G`
has a Hall `π`-subgroup for every set of primes `π`. -/
theorem exists_isHallSubgroup_of_forall_exists_sylowComplement [Finite G]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ H : Subgroup G, IsHallSubgroup ({p}ᶜ : Set ℕ) H)
    (π : Set ℕ) :
    ∃ H : Subgroup G, IsHallSubgroup π H := by
  classical
  have hall : ∀ q : ℕ, ∃ H : Subgroup G, IsHallSubgroup ({q}ᶜ : Set ℕ) H := by
    intro q
    by_cases hq : q.Prime ∧ q ∣ Nat.card G
    · exact h q hq.1 hq.2
    · by_cases hqp : q.Prime
      · exact ⟨⊤, isHallSubgroup_top_of_not_dvd_card fun hdvd => hq ⟨hqp, hdvd⟩⟩
      · refine ⟨⊤, isHallSubgroup_top_of_isPiGroup (isPiGroup_iff_card.mpr fun r hr _ => ?_)⟩
        intro hrq
        exact hqp (Set.mem_singleton_iff.mp hrq ▸ hr)
  choose C hC using hall
  set T : Finset ℕ := (Nat.card G).primeFactors.filter (· ∉ π)
  refine ⟨T.inf C, ?_⟩
  have hT := isHallSubgroup_finset_inf_complements T C fun q _ => hC q
  refine hT.of_iff_on_prime_dvd_card fun p hp hdvd => ?_
  simp [T, hp, hdvd, Nat.card_pos.ne']

/-- **Existence of a Sylow Basis from a Sylow Complement System** (Hall 1937; Isaacs Thm. 3.14):
if every prime divisor `p` of `Nat.card G` has a Sylow `p`-complement in `G`, then `G` admits a
family of Sylow `p`-subgroups `P` that pairwise permute (`(P p : Set G) * (P q : Set G) =
(P q : Set G) * (P p : Set G)`), satisfy `|P p ⊔ P q| = |P p| * |P q|` for `p ≠ q`, and generate
a Hall `π`-subgroup `⨆ (p ∈ π), P p` for every set of primes `π`. -/
theorem exists_sylowBasis_of_forall_exists_sylowComplement [Finite G]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ H : Subgroup G, IsHallSubgroup ({p}ᶜ : Set ℕ) H) :
    ∃ P : (p : ℕ) → [Fact p.Prime] → Sylow p G,
      (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
        ((P p : Subgroup G) : Set G) * ((P q : Subgroup G) : Set G) =
          ((P q : Subgroup G) : Set G) * ((P p : Subgroup G) : Set G)) ∧
      (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q →
        Nat.card ((P p : Subgroup G) ⊔ (P q : Subgroup G) : Subgroup G) =
          Nat.card (P p : Subgroup G) * Nat.card (P q : Subgroup G)) ∧
      (∀ π : Set ℕ,
        IsHallSubgroup π (⨆ (p : ℕ) (_ : p ∈ π) (_ : Fact p.Prime), (P p : Subgroup G))) := by
  classical
  have hall : ∀ q : ℕ, ∃ H : Subgroup G, IsHallSubgroup ({q}ᶜ : Set ℕ) H := by
    intro q
    by_cases hq : q.Prime ∧ q ∣ Nat.card G
    · exact h q hq.1 hq.2
    · by_cases hqp : q.Prime
      · exact ⟨⊤, isHallSubgroup_top_of_not_dvd_card fun hdvd => hq ⟨hqp, hdvd⟩⟩
      · refine ⟨⊤, isHallSubgroup_top_of_isPiGroup (isPiGroup_iff_card.mpr fun r hr _ => ?_)⟩
        intro hrq
        exact hqp (Set.mem_singleton_iff.mp hrq ▸ hr)
  choose C hC using hall
  set S : Finset ℕ := (Nat.card G).primeFactors
  have hPp_hall : ∀ p : ℕ, IsHallSubgroup ({p} : Set ℕ) ((S.erase p).inf C) := by
    intro p
    refine (isHallSubgroup_finset_inf_complements (S.erase p) C fun q _ => hC q).of_iff_on_prime_dvd_card ?_
    intro r hr hdvd
    have hrS : r ∈ S := Nat.mem_primeFactors.mpr ⟨hr, hdvd, Nat.card_pos.ne'⟩
    simp [hrS]
  have hP_exists : ∀ (p : ℕ) [Fact p.Prime],
      ∃ Q : Sylow p G, (Q : Subgroup G) = (S.erase p).inf C := by
    intro p _
    exact isHallSubgroup_singleton_iff_exists_sylow.mp (hPp_hall p)
  let P : (p : ℕ) → [Fact p.Prime] → Sylow p G := fun p _ => Classical.choose (hP_exists p)
  have hP_eq : ∀ (p : ℕ) [Fact p.Prime], (P p : Subgroup G) = (S.erase p).inf C :=
    fun p _ => Classical.choose_spec (hP_exists p)
  -- For `p ≠ q`, `(P p : Set G) * (P q : Set G) = ((S.erase p).erase q).inf C`.
  have hprod_eq : ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      ((P p : Subgroup G) : Set G) * ((P q : Subgroup G) : Set G) =
        ((((S.erase p).erase q).inf C : Subgroup G) : Set G) := by
    intro p q hp hq hpq
    set Hpq : Subgroup G := ((S.erase p).erase q).inf C
    have hHpq : IsHallSubgroup ({p, q} : Set ℕ) Hpq := by
      refine (isHallSubgroup_finset_inf_complements ((S.erase p).erase q) C fun r _ =>
        hC r).of_iff_on_prime_dvd_card ?_
      intro r hr hdvd
      have hrS : r ∈ S := Nat.mem_primeFactors.mpr ⟨hr, hdvd, Nat.card_pos.ne'⟩
      simp only [Finset.coe_erase, Set.mem_compl_iff, Set.mem_sdiff, Finset.mem_coe,
        Set.mem_singleton_iff, Set.mem_insert_iff, hrS, true_and]
      tauto
    have hPp_le : (P p : Subgroup G) ≤ Hpq := by
      rw [hP_eq p]
      exact Finset.inf_mono (Finset.erase_subset q (S.erase p))
    have hPq_le : (P q : Subgroup G) ≤ Hpq := by
      rw [hP_eq q]
      refine Finset.inf_mono ?_
      rw [Finset.erase_right_comm]
      exact Finset.erase_subset p (S.erase q)
    have hsub : ((P p : Subgroup G) : Set G) * ((P q : Subgroup G) : Set G) ⊆ (Hpq : Set G) := by
      rintro x ⟨a, ha, b, hb, rfl⟩
      exact Hpq.mul_mem (hPp_le ha) (hPq_le hb)
    have hinf_bot : (P p : Subgroup G) ⊓ (P q : Subgroup G) = ⊥ := by
      have hp_pi : IsPiGroup {p} (P p : Subgroup G) := (hP_eq p ▸ hPp_hall p).1
      have hq_pi : IsPiGroup {q} (P q : Subgroup G) := (hP_eq q ▸ hPp_hall q).1
      exact hp_pi.inf_eq_bot_of_disjoint hq_pi (Set.disjoint_singleton.mpr hpq)
    have hcard_mul : Nat.card (((P p : Subgroup G) : Set G) * ((P q : Subgroup G) : Set G)) =
        Nat.card (P p : Subgroup G) * Nat.card (P q : Subgroup G) := by
      have hf := card_mul_card_inf (P p : Subgroup G) (P q : Subgroup G)
      rw [hinf_bot, Subgroup.card_bot, mul_one] at hf
      exact hf
    have hcard_Hpq : Nat.card (P p : Subgroup G) * Nat.card (P q : Subgroup G) = Nat.card Hpq := by
      apply Nat.eq_of_factorization_eq
        (Nat.mul_pos Nat.card_pos Nat.card_pos).ne' Nat.card_pos.ne'
      intro r
      rw [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply]
      have hPpH : IsHallSubgroup {p} (P p : Subgroup G) := hP_eq p ▸ hPp_hall p
      have hPqH : IsHallSubgroup {q} (P q : Subgroup G) := hP_eq q ▸ hPp_hall q
      by_cases hrp : r = p
      · subst hrp
        rw [hPpH.factorization_card_of_mem rfl,
          hPqH.factorization_card_of_not_mem (by simpa using hpq),
          hHpq.factorization_card_of_mem (Or.inl rfl), add_zero]
      · by_cases hrq : r = q
        · subst hrq
          rw [hPpH.factorization_card_of_not_mem (by simpa using hrp),
            hPqH.factorization_card_of_mem rfl,
            hHpq.factorization_card_of_mem (Or.inr rfl), zero_add]
        · rw [hPpH.factorization_card_of_not_mem (by simpa using hrp),
            hPqH.factorization_card_of_not_mem (by simpa using hrq),
            hHpq.factorization_card_of_not_mem (by simp [hrp, hrq]), add_zero]
    have hncard : (((P p : Subgroup G) : Set G) * ((P q : Subgroup G) : Set G)).ncard =
        (Hpq : Set G).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcard_mul, hcard_Hpq]; rfl
    exact Set.eq_of_subset_of_ncard_le hsub hncard.ge
  refine ⟨P, ?_, ?_, ?_⟩
  · -- Pairwise permutability.
    intro p q _ _
    by_cases hpq : p = q
    · subst hpq; rfl
    · rw [hprod_eq p q hpq, hprod_eq q p (Ne.symm hpq), Finset.erase_right_comm]
  · -- `Nat.card (P p ⊔ P q) = Nat.card (P p) * Nat.card (P q)` for `p ≠ q`.
    intro p q _ _ hpq
    set Hpq : Subgroup G := ((S.erase p).erase q).inf C
    have hPp_le : (P p : Subgroup G) ≤ Hpq := by
      rw [hP_eq p]
      exact Finset.inf_mono (Finset.erase_subset q (S.erase p))
    have hPq_le : (P q : Subgroup G) ≤ Hpq := by
      rw [hP_eq q]
      refine Finset.inf_mono ?_
      rw [Finset.erase_right_comm]
      exact Finset.erase_subset p (S.erase q)
    have hsup_eq : (P p : Subgroup G) ⊔ (P q : Subgroup G) = Hpq := by
      refine le_antisymm (sup_le hPp_le hPq_le) ?_
      intro x hx
      have hx' : x ∈ ((P p : Subgroup G) : Set G) * ((P q : Subgroup G) : Set G) := by
        rw [hprod_eq p q hpq]
        exact hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx'
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)
    have hinf_bot : (P p : Subgroup G) ⊓ (P q : Subgroup G) = ⊥ := by
      have hp_pi : IsPiGroup {p} (P p : Subgroup G) := (hP_eq p ▸ hPp_hall p).1
      have hq_pi : IsPiGroup {q} (P q : Subgroup G) := (hP_eq q ▸ hPp_hall q).1
      exact hp_pi.inf_eq_bot_of_disjoint hq_pi (Set.disjoint_singleton.mpr hpq)
    have hf := card_mul_card_inf (P p : Subgroup G) (P q : Subgroup G)
    rw [hinf_bot, Subgroup.card_bot, mul_one, hprod_eq p q hpq] at hf
    rw [hsup_eq]
    exact hf
  · -- For every `π : Set ℕ`, `⨆ (p ∈ π), P p` is a Hall `π`-subgroup.
    intro π
    set K : Subgroup G := ⨆ (p : ℕ) (_ : p ∈ π) (_ : Fact p.Prime), (P p : Subgroup G)
    set T : Finset ℕ := S.filter (· ∉ π)
    set Hπ : Subgroup G := T.inf C
    have hHπ : IsHallSubgroup π Hπ := by
      refine (isHallSubgroup_finset_inf_complements T C fun q _ => hC q).of_iff_on_prime_dvd_card ?_
      intro r hr hdvd
      have hrS : r ∈ S := Nat.mem_primeFactors.mpr ⟨hr, hdvd, Nat.card_pos.ne'⟩
      simp [T, hrS]
    have hK_le : K ≤ Hπ := by
      refine iSup_le fun p => iSup_le fun hpπ => iSup_le fun hp => ?_
      rw [hP_eq p]
      refine Finset.inf_mono fun q hq => ?_
      rw [Finset.mem_filter] at hq
      exact Finset.mem_erase.mpr ⟨fun hqp => hq.2 (hqp ▸ hpπ), hq.1⟩
    have hK_pi : IsPiGroup π K :=
      hHπ.1.of_injective (Subgroup.inclusion hK_le) (Subgroup.inclusion_injective hK_le)
    have hcard_eq : Nat.card K = Nat.card Hπ := by
      apply Nat.eq_of_factorization_eq Nat.card_pos.ne' Nat.card_pos.ne'
      intro r
      have hle_fac : (Nat.card K).factorization r ≤ (Nat.card Hπ).factorization r :=
        (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
          (Subgroup.card_dvd_of_le hK_le) r
      by_cases hr : r.Prime
      · by_cases hrπ : r ∈ π
        · have hfact : Fact r.Prime := ⟨hr⟩
          have hPr_le : (P r : Subgroup G) ≤ K :=
            le_iSup_of_le r (le_iSup_of_le hrπ (le_iSup_of_le hfact le_rfl))
          have hge_fac : (Nat.card (P r : Subgroup G)).factorization r ≤
              (Nat.card K).factorization r :=
            (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
              (Subgroup.card_dvd_of_le hPr_le) r
          have hPr_fac : (Nat.card (P r : Subgroup G)).factorization r =
              (Nat.card G).factorization r :=
            (hP_eq r ▸ hPp_hall r).factorization_card_of_mem rfl
          rw [hHπ.factorization_card_of_mem hrπ] at hle_fac ⊢
          omega
        · rw [hHπ.factorization_card_of_not_mem hrπ] at hle_fac ⊢
          omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hr,
          Nat.factorization_eq_zero_of_not_prime _ hr]
    exact isHallSubgroup_of_card_eq hHπ hK_pi hcard_eq

/-- **Existence of a Sylow Basis for Finite Solvable Groups** (Hall 1937; Robinson §9.2;
Isaacs Thm. 3.14): every finite solvable group admits a pairwise permutable Sylow basis whose
partial joins give Hall `π`-subgroups for every set of primes `π`. -/
theorem exists_sylowBasis_of_isSolvable [Finite G] [Group.IsSolvable G] :
    ∃ P : (p : ℕ) → [Fact p.Prime] → Sylow p G,
      (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
        ((P p : Subgroup G) : Set G) * ((P q : Subgroup G) : Set G) =
          ((P q : Subgroup G) : Set G) * ((P p : Subgroup G) : Set G)) ∧
      (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q →
        Nat.card ((P p : Subgroup G) ⊔ (P q : Subgroup G) : Subgroup G) =
          Nat.card (P p : Subgroup G) * Nat.card (P q : Subgroup G)) ∧
      (∀ π : Set ℕ,
        IsHallSubgroup π (⨆ (p : ℕ) (_ : p ∈ π) (_ : Fact p.Prime), (P p : Subgroup G))) :=
  exists_sylowBasis_of_forall_exists_sylowComplement fun p _ _ =>
    exists_isHallSubgroup_of_isSolvable ({p}ᶜ : Set ℕ)

end SylowComplementIntersections

section HallConverse

universe u

/-- A positive integer with at most two distinct prime factors has the form `p ^ a * q ^ b`
with `p, q` prime. -/
private lemma eq_prime_pow_mul_prime_pow_of_card_primeFactors_le_two {m : ℕ} (hm : m ≠ 0)
    (hcard : m.primeFactors.card ≤ 2) :
    ∃ (p q a b : ℕ), p.Prime ∧ q.Prime ∧ m = p ^ a * q ^ b := by
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hm
  interval_cases hc : m.primeFactors.card
  · have hempty : m.primeFactors = ∅ := Finset.card_eq_zero.mp hc
    rw [hempty, Finset.prod_empty] at hprod
    exact ⟨2, 2, 0, 0, Nat.prime_two, Nat.prime_two, by simpa using hprod.symm⟩
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc
    have hp_mem : p ∈ m.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    rw [hp_eq, Finset.prod_singleton] at hprod
    exact ⟨p, 2, m.factorization p, 0, hp, Nat.prime_two, by simpa using hprod.symm⟩
  · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hc
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hpq_eq ▸ Finset.mem_insert_self p {q})
    have hq : q.Prime :=
      Nat.prime_of_mem_primeFactors (hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    rw [hpq_eq, Finset.prod_pair hpq] at hprod
    exact ⟨p, q, m.factorization p, m.factorization q, hp, hq, hprod.symm⟩

private theorem isSolvable_of_sylowComplements_aux (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
      (∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ H : Subgroup G, IsHallSubgroup ({p}ᶜ : Set ℕ) H) →
      Group.IsSolvable G := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ hcardG hcomp
    classical
    set S : Finset ℕ := (Nat.card G).primeFactors
    by_cases hle2 : S.card ≤ 2
    · obtain ⟨p, q, a, b, hp, hq, heq⟩ :=
        eq_prime_pow_mul_prime_pow_of_card_primeFactors_le_two Nat.card_pos.ne' hle2
      exact TruthMines.Core.RepresentationTheory.Burnside.isSolvable_of_card_eq_prime_pow_mul_prime_pow
        hp hq heq
    · -- `3 ≤ S.card`: every Sylow complement `C s` (`s ∈ S`) is proper and solvable by IH.
      have hge3 : 3 ≤ S.card := by omega
      have hexC : ∀ s : ℕ, ∃ H : Subgroup G, s ∈ S → IsHallSubgroup ({s}ᶜ : Set ℕ) H := by
        intro s
        by_cases hs : s ∈ S
        · obtain ⟨H, hH⟩ := hcomp s (Nat.prime_of_mem_primeFactors hs)
            (Nat.dvd_of_mem_primeFactors hs)
          exact ⟨H, fun _ => hH⟩
        · exact ⟨⊤, fun h => absurd h hs⟩
      choose C hC using hexC
      have hC_solv : ∀ s ∈ S, Group.IsSolvable (C s) := by
        intro s hs
        have hCs : IsHallSubgroup ({s}ᶜ : Set ℕ) (C s) := hC s hs
        have hs_prime : s.Prime := Nat.prime_of_mem_primeFactors hs
        have hs_dvd : s ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hs
        have hCs_lt : Nat.card (C s) < n := by
          rw [← hcardG]
          have hle : Nat.card (C s) ≤ Nat.card G :=
            Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card (C s))
          refine lt_of_le_of_ne hle fun heq => ?_
          have : s ∈ ({s}ᶜ : Set ℕ) := hCs.1.prime_mem_of_dvd_card hs_prime (heq ▸ hs_dvd)
          exact this rfl
        refine ih (Nat.card (C s)) hCs_lt (C s) rfl fun u hu hu_dvd => ?_
        have hu_dvdG : u ∣ Nat.card G := hu_dvd.trans (Subgroup.card_subgroup_dvd_card (C s))
        have huS : u ∈ S := Nat.mem_primeFactors.mpr ⟨hu, hu_dvdG, Nat.card_pos.ne'⟩
        have hus : u ≠ s := by
          have : u ∈ ({s}ᶜ : Set ℕ) := hCs.1.prime_mem_of_dvd_card hu hu_dvd
          exact this
        have hCu : IsHallSubgroup ({u}ᶜ : Set ℕ) (C u) := hC u huS
        have hunion : ∀ v : ℕ, v.Prime → v ∣ Nat.card G → v ∈ ({u}ᶜ : Set ℕ) ∪ ({s}ᶜ : Set ℕ) := by
          intro v _ _
          by_cases hvu : v = u
          · right; subst hvu; exact hus
          · left; exact hvu
        exact ⟨(C u).subgroupOf (C s), hCu.subgroupOf_of_union hCs hunion⟩
      -- Pick `r ∈ S`; `C r` is a nontrivial finite solvable group.
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r, hrS⟩ := hS_ne
      have hCr_solv : Group.IsSolvable (C r) := hC_solv r hrS
      have hCr_hall : IsHallSubgroup ({r}ᶜ : Set ℕ) (C r) := hC r hrS
      have hCr_nt : Nontrivial (C r) := by
        have hEr_ne : (S.erase r).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hrS]
          omega
        obtain ⟨p, hpEr⟩ := hEr_ne
        have hpr : p ≠ r := (Finset.mem_erase.mp hpEr).1
        have hpS : p ∈ S := (Finset.mem_erase.mp hpEr).2
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hpS
        have hp_dvdG : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hpS
        have hp_dvdCr : p ∣ Nat.card (C r) := by
          have hmul := Subgroup.card_mul_index (C r)
          rw [← hmul] at hp_dvdG
          exact (hp.dvd_mul.mp hp_dvdG).resolve_right fun h => hCr_hall.2.2 p hp h hpr
        have hgt1 : 1 < Nat.card (C r) := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hp_dvdCr)
        exact Finite.one_lt_card_iff_nontrivial.mp hgt1
      -- Take a minimal normal `l`-subgroup `M'` of the solvable group `C r`.
      obtain ⟨l, M', hl, hM'_norm, hM'_ne, hM'_pgrp, _, _, _⟩ :=
        exists_minimal_normal_isPGroup_of_isSolvable (G := C r)
      have : M'.Normal := hM'_norm
      have hl_dvdM' : l ∣ Nat.card M' := by
        have : Fact l.Prime := ⟨hl⟩
        have hM'_nt : Nontrivial M' := (Subgroup.nontrivial_iff_ne_bot M').mpr hM'_ne
        obtain ⟨k, hk_pos, hk_card⟩ := hM'_pgrp.nontrivial_iff_card.mp hM'_nt
        rw [hk_card]
        exact dvd_pow_self l hk_pos.ne'
      have hl_dvdCr : l ∣ Nat.card (C r) := hl_dvdM'.trans (Subgroup.card_subgroup_dvd_card M')
      have hl_dvdG : l ∣ Nat.card G := hl_dvdCr.trans (Subgroup.card_subgroup_dvd_card (C r))
      have hlS : l ∈ S := Nat.mem_primeFactors.mpr ⟨hl, hl_dvdG, Nat.card_pos.ne'⟩
      have hlr : l ≠ r := hCr_hall.1.prime_mem_of_dvd_card hl hl_dvdCr
      -- Pick a third prime `t ∈ S` distinct from both `r` and `l`.
      have hE_ne : ((S.erase r).erase l).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlr, hlS⟩),
          Finset.card_erase_of_mem hrS]
        omega
      obtain ⟨t, htE⟩ := hE_ne
      have htl : t ≠ l := (Finset.mem_erase.mp htE).1
      have htr : t ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp htE).2).1
      have htS : t ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp htE).2).2
      have hCt_hall : IsHallSubgroup ({t}ᶜ : Set ℕ) (C t) := hC t htS
      have hCt_solv : Group.IsSolvable (C t) := hC_solv t htS
      -- By Hall's containment theorem in `C r`, `M' ≤ (C t).subgroupOf (C r)` since `M' ⊴ C r`.
      have hunion_tr : ∀ v : ℕ, v.Prime → v ∣ Nat.card G → v ∈ ({t}ᶜ : Set ℕ) ∪ ({r}ᶜ : Set ℕ) := by
        intro v _ _
        by_cases hvt : v = t
        · right; subst hvt; exact htr
        · left; exact hvt
      have hCtCr_hall : IsHallSubgroup ({t}ᶜ : Set ℕ) ((C t).subgroupOf (C r)) :=
        hCt_hall.subgroupOf_of_union hCr_hall hunion_tr
      have hM'_pi : IsPiGroup ({t}ᶜ : Set ℕ) M' :=
        ((isPiGroup_singleton_iff_isPGroup hl).mpr hM'_pgrp).mono
          (Set.singleton_subset_iff.mpr (Ne.symm htl))
      obtain ⟨x, hx⟩ :=
        exists_le_conj_of_isPiGroup_of_isHallSubgroup_of_isSolvable hM'_pi hCtCr_hall
      have hM'_le_Ct : M' ≤ (C t).subgroupOf (C r) := by
        intro m hm
        have hconj_m : x * m * x⁻¹ ∈ M' := hM'_norm.conj_mem m hm x
        have hmem := hx hconj_m
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmem
        have hEq : (MulAut.conj x)⁻¹ • (x * m * x⁻¹) = m := by
          change x⁻¹ * (x * m * x⁻¹) * x = m
          group
        rwa [hEq] at hmem
      -- Form `N = normalClosure (M'.map (C r).subtype)`; then `N ≠ ⊥` and `N ≤ C t`.
      set M : Subgroup G := M'.map (C r).subtype
      set N : Subgroup G := Subgroup.normalClosure (M : Set G)
      have hN_ne_bot : N ≠ ⊥ := by
        intro hbot
        have hM_le_N : M ≤ N := Subgroup.subset_normalClosure
        have hM_bot : M = ⊥ := le_bot_iff.mp (hM_le_N.trans hbot.le)
        have : M' = ⊥ := by
          apply Subgroup.map_injective (C r).subtype_injective
          rwa [Subgroup.map_bot]
        exact hM'_ne this
      have hM_le_Ct : M ≤ C t := by
        rintro g ⟨m, hm, rfl⟩
        exact hM'_le_Ct hm
      have hN_le_Ct : N ≤ C t := by
        have hprod_univ : ((C t : Set G) * (C r : Set G)) = Set.univ :=
          hCt_hall.mul_eq_univ_of_union hCr_hall hunion_tr
        change Subgroup.closure _ ≤ C t
        rw [Subgroup.closure_le]
        intro z hz
        obtain ⟨m, hm, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hz
        obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
        have hg_mem : g ∈ (C t : Set G) * (C r : Set G) := hprod_univ ▸ Set.mem_univ g
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg_mem
        obtain ⟨m', hm', rfl⟩ := hm
        have hbm : b * (m' : G) * b⁻¹ ∈ M := by
          refine ⟨⟨b, hb⟩ * m' * ⟨b, hb⟩⁻¹, hM'_norm.conj_mem m' hm' ⟨b, hb⟩, rfl⟩
        have hbm_Ct : b * (m' : G) * b⁻¹ ∈ C t := hM_le_Ct hbm
        have heq : (a * b) * (m' : G) * (a * b)⁻¹ = a * (b * (m' : G) * b⁻¹) * a⁻¹ := by group
        show (a * b) * (m' : G) * (a * b)⁻¹ ∈ C t
        rw [heq]
        exact (C t).mul_mem ((C t).mul_mem ha hbm_Ct) ((C t).inv_mem ha)
      -- `N` is solvable as a subgroup of `C t`, and `G ⧸ N` is solvable by IH.
      have hN_solv : Group.IsSolvable N :=
        Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hN_le_Ct)
      have hQ_lt : Nat.card (G ⧸ N) < n := by
        rw [← hcardG, ← Subgroup.index_eq_card]
        have hN_gt : 1 < Nat.card N :=
          Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot N).mpr hN_ne_bot)
        have hmul := Subgroup.card_mul_index N
        have hidx_pos : 0 < N.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
        nlinarith
      have hQ_solv : Group.IsSolvable (G ⧸ N) := by
        refine ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) rfl fun s hs hs_dvd => ?_
        have hs_dvdG : s ∣ Nat.card G := by
          rw [← Subgroup.index_eq_card] at hs_dvd
          exact hs_dvd.trans (Subgroup.index_dvd_card N)
        have hsS : s ∈ S := Nat.mem_primeFactors.mpr ⟨hs, hs_dvdG, Nat.card_pos.ne'⟩
        exact ⟨(C s).map (QuotientGroup.mk' N), (hC s hsS).map_quotientMk⟩
      exact Group.isSolvable_of_subgroup_quotient N

/-- **Philip Hall's Converse Theorem** (Hall 1937; Robinson §9.1 Thm. 9.1.8; Isaacs Thm. 3.20):
if a finite group `G` has a Sylow `p`-complement (Hall `{p}ᶜ`-subgroup) for every prime `p`
dividing `Nat.card G`, then `G` is solvable. -/
theorem isSolvable_of_forall_exists_sylowComplement {G : Type*} [Group G] [Finite G]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ H : Subgroup G, IsHallSubgroup ({p}ᶜ : Set ℕ) H) :
    Group.IsSolvable G :=
  isSolvable_of_sylowComplements_aux (Nat.card G) G rfl h

/-- **Hall's Solvability Criterion (Sylow complements for prime divisors)**: a finite group `G` is
solvable if and only if it possesses a Sylow `p`-complement for every prime `p ∣ Nat.card G`
(Hall 1937; Robinson §9.1 Thm. 9.1.8; Isaacs Thm. 3.20). -/
theorem isSolvable_iff_forall_exists_sylowComplement {G : Type*} [Group G] [Finite G] :
    Group.IsSolvable G ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ H : Subgroup G, IsHallSubgroup ({p}ᶜ : Set ℕ) H :=
  ⟨fun _ p _ _ => exists_isHallSubgroup_of_isSolvable ({p}ᶜ : Set ℕ),
    isSolvable_of_forall_exists_sylowComplement⟩

/-- **Hall's Solvability Criterion (all primes)**: a finite group `G` is solvable if and only if it
possesses a Sylow `p`-complement for every prime `p`. -/
theorem isSolvable_iff_forall_prime_exists_sylowComplement {G : Type*} [Group G] [Finite G] :
    Group.IsSolvable G ↔
      ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsHallSubgroup ({p}ᶜ : Set ℕ) H :=
  ⟨fun _ p _ => exists_isHallSubgroup_of_isSolvable ({p}ᶜ : Set ℕ),
    fun h => isSolvable_of_forall_exists_sylowComplement fun p hp _ => h p hp⟩

/-- **Hall's Solvability Criterion (Hall `π`-subgroups)**: a finite group `G` is solvable if and
only if it possesses a Hall `π`-subgroup for every set of primes `π`. -/
theorem isSolvable_iff_forall_exists_isHallSubgroup {G : Type*} [Group G] [Finite G] :
    Group.IsSolvable G ↔ ∀ π : Set ℕ, ∃ H : Subgroup G, IsHallSubgroup π H :=
  ⟨fun _ π => exists_isHallSubgroup_of_isSolvable π,
    fun h => isSolvable_of_forall_exists_sylowComplement fun p _ _ => h ({p}ᶜ : Set ℕ)⟩

end HallConverse

end TruthMines.Core.GroupTheory.HallSubgroups
