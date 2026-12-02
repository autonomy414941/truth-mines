import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Bi-Twisted Conjugacy Upper Bounds

This module defines bi-twisted conjugacy classes, the Reidemeister number `R(φ, ψ)` of a pair
of endomorphisms `φ, ψ : G →* G`, subgroup conjugation orbit counts, and the prime parameters
`(smallestPrimeDivisor G, companionPrimeParam G)` appearing in Proposition 3.9
(`prop:upperboundBiTwistedConjugacyNumbers`) and Question 3.12 (Section 3) of Pieter Senden and
Sam Tertooy, *Bi-twisted conjugacy in finite groups* (`arXiv:2603.01679v2`, *Mathematische
Nachrichten*, 2026).

All definitions and theorems are universe-polymorphic (`G : Type u`).
-/

set_option autoImplicit false

namespace BiTwistedConjugacyUpperBound

universe u

section Relations

variable {G : Type u} [Group G]

/-- Bi-twisted conjugacy relation on a group `G` for endomorphisms `φ, ψ : G →* G`:
`x` and `y` are `(φ, ψ)`-twisted conjugate if `y = φ g * x * (ψ g)⁻¹` for some `g : G`. -/
def BiTwistedConjRel (φ ψ : G →* G) (x y : G) : Prop :=
  ∃ g : G, y = φ g * x * (ψ g)⁻¹

/-- `BiTwistedConjRel φ ψ` is an equivalence relation on `G`. -/
theorem biTwistedConjRel_equivalence (φ ψ : G →* G) :
    Equivalence (BiTwistedConjRel φ ψ) where
  refl x := ⟨1, by simp⟩
  symm := by
    rintro x y ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    simp [mul_assoc]
  trans := by
    rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨h * g, ?_⟩
    simp [mul_assoc]

/-- The setoid on `G` defined by bi-twisted conjugacy for `φ, ψ : G →* G`. -/
def biTwistedSetoid (φ ψ : G →* G) : Setoid G where
  r := BiTwistedConjRel φ ψ
  iseqv := biTwistedConjRel_equivalence φ ψ

/-- The type of `(φ, ψ)`-twisted conjugacy classes of `G`. -/
abbrev BiTwistedClasses (φ ψ : G →* G) : Type u :=
  Quotient (biTwistedSetoid φ ψ)

/-- The Reidemeister number `R(φ, ψ)`, defined as the cardinality of the set of `(φ, ψ)`-twisted
conjugacy classes of `G`. -/
noncomputable def reidemeisterNumber (φ ψ : G →* G) : ℕ :=
  Nat.card (BiTwistedClasses φ ψ)

/-- Conjugation relation on `G` by a subgroup `H ≤ G`: `y = h * x * h⁻¹` for some `h ∈ H`. -/
def SubgroupConjRel (H : Subgroup G) (x y : G) : Prop :=
  ∃ h ∈ H, y = h * x * h⁻¹

/-- `SubgroupConjRel H` is an equivalence relation on `G`. -/
theorem subgroupConjRel_equivalence (H : Subgroup G) :
    Equivalence (SubgroupConjRel H) where
  refl x := ⟨1, H.one_mem, by simp⟩
  symm := by
    rintro x y ⟨h, hh, rfl⟩
    refine ⟨h⁻¹, H.inv_mem hh, ?_⟩
    simp [mul_assoc]
  trans := by
    rintro x y z ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    refine ⟨h * g, H.mul_mem hh hg, ?_⟩
    simp [mul_assoc]

/-- The setoid on `G` defined by conjugation by a subgroup `H ≤ G`. -/
def subgroupConjSetoid (H : Subgroup G) : Setoid G where
  r := SubgroupConjRel H
  iseqv := subgroupConjRel_equivalence H

/-- The type of `H`-conjugacy orbits in `G`. -/
abbrev SubgroupConjClasses (H : Subgroup G) : Type u :=
  Quotient (subgroupConjSetoid H)

/-- The number of conjugation orbits of a subgroup `H ≤ G` acting on `G`. -/
noncomputable def subgroupConjOrbits (H : Subgroup G) : ℕ :=
  Nat.card (SubgroupConjClasses H)

/-- The bi-twisted conjugation action of `G` on itself given by `g • x = φ g * x * (ψ g)⁻¹`. -/
@[instance_reducible]
def biTwistedMulAction (φ ψ : G →* G) : MulAction G G where
  smul g x := φ g * x * (ψ g)⁻¹
  one_smul x := show φ 1 * x * (ψ 1)⁻¹ = x by simp
  mul_smul g h x := show φ (g * h) * x * (ψ (g * h))⁻¹ = φ g * (φ h * x * (ψ h)⁻¹) * (ψ g)⁻¹ by
    simp [mul_assoc]

/-- The conjugation action of a subgroup `H ≤ G` on `G` given by `h • x = h * x * h⁻¹`. -/
@[instance_reducible]
def subgroupConjMulAction (H : Subgroup G) : MulAction H G where
  smul h x := (h : G) * x * (h : G)⁻¹
  one_smul x := show (1 : G) * x * (1 : G)⁻¹ = x by simp
  mul_smul g h x :=
    show ((g : G) * (h : G)) * x * ((g : G) * (h : G))⁻¹ =
        (g : G) * ((h : G) * x * (h : G)⁻¹) * (g : G)⁻¹ by
      simp [mul_assoc]

/-- `biTwistedSetoid φ ψ` coincides with the orbit relation of `biTwistedMulAction φ ψ`. -/
theorem biTwistedSetoid_eq_orbitRel (φ ψ : G →* G) :
    biTwistedSetoid φ ψ = @MulAction.orbitRel G G _ (biTwistedMulAction φ ψ) := by
  let _ : MulAction G G := biTwistedMulAction φ ψ
  ext x y
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, show φ g⁻¹ * (φ g * x * (ψ g)⁻¹) * (ψ g⁻¹)⁻¹ = x by simp [mul_assoc]⟩
  · rintro ⟨g, hg⟩
    have hg' : φ g * y * (ψ g)⁻¹ = x := hg
    refine ⟨g⁻¹, ?_⟩
    rw [← hg']
    simp [mul_assoc]

/-- `subgroupConjSetoid H` coincides with the orbit relation of `subgroupConjMulAction H`. -/
theorem subgroupConjSetoid_eq_orbitRel (H : Subgroup G) :
    subgroupConjSetoid H = @MulAction.orbitRel H G _ (subgroupConjMulAction H) := by
  let _ : MulAction H G := subgroupConjMulAction H
  ext x y
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h⁻¹, H.inv_mem hh⟩,
      show h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ = x by simp [mul_assoc]⟩
  · rintro ⟨⟨h, hh⟩, hg⟩
    have hg' : h * y * h⁻¹ = x := hg
    refine ⟨h⁻¹, H.inv_mem hh, ?_⟩
    rw [← hg']
    simp [mul_assoc]

/-- `subgroupConjOrbits H` equals the cardinality of the orbit quotient of `subgroupConjMulAction H`. -/
theorem subgroupConjOrbits_eq_card_orbitRelQuotient (H : Subgroup G) :
    subgroupConjOrbits H =
      Nat.card (@MulAction.orbitRel.Quotient H G _ (subgroupConjMulAction H)) := by
  unfold subgroupConjOrbits SubgroupConjClasses MulAction.orbitRel.Quotient
  rw [subgroupConjSetoid_eq_orbitRel H]

/-- For equal endomorphisms `φ = ψ`, the Reidemeister number `R(φ, φ)` equals the number of
conjugation orbits of `φ.range` on `G`. -/
theorem reidemeisterNumber_self_eq_subgroupConjOrbits (φ : G →* G) :
    reidemeisterNumber φ φ = subgroupConjOrbits φ.range := by
  have hset : biTwistedSetoid φ φ = subgroupConjSetoid φ.range := by
    ext x y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨φ g, ⟨g, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
  unfold reidemeisterNumber BiTwistedClasses subgroupConjOrbits SubgroupConjClasses
  rw [hset]

/-- Every non-abelian group is nontrivial. -/
theorem nontrivial_of_not_isMulCommutative (hG : ¬ IsMulCommutative G) : Nontrivial G := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hG ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩

end Relations

section PrimeParameters

variable {G : Type u} [Group G] [Fintype G]

/-- The smallest prime divisor of `|G|` (or `1` if `|G| = 1`). -/
def smallestPrimeDivisor (G : Type u) [Group G] [Fintype G] : ℕ :=
  (Fintype.card G).minFac

/-- The companion prime parameter `q` from Proposition 3.9
(`prop:upperboundBiTwistedConjugacyNumbers`) of Senden and Tertooy (`arXiv:2603.01679v2`):
if `p ^ 3 ∣ |G|` then `q = p`; otherwise `q` is the smallest prime divisor of `|G|` strictly
greater than `p` (defaulting to `p` when `|G| ∈ {1, p, p²}`, which only occurs for abelian
groups). -/
def companionPrimeParam (G : Type u) [Group G] [Fintype G] : ℕ :=
  let p := smallestPrimeDivisor G
  if p ^ 3 ∣ Fintype.card G then p
  else
    let pFree := Fintype.card G / p ^ (Fintype.card G).factorization p
    if 1 < pFree then pFree.minFac else p

theorem smallestPrimeDivisor_dvd_card (G : Type u) [Group G] [Fintype G] :
    smallestPrimeDivisor G ∣ Fintype.card G :=
  Nat.minFac_dvd (Fintype.card G)

theorem smallestPrimeDivisor_prime [Nontrivial G] :
    (smallestPrimeDivisor G).Prime :=
  Nat.minFac_prime (Fintype.one_lt_card.ne')

theorem smallestPrimeDivisor_le_of_dvd {d : ℕ} (hd : 1 < d) (hdvd : d ∣ Fintype.card G) :
    smallestPrimeDivisor G ≤ d := by
  have hmin : d.minFac ∣ Fintype.card G := (Nat.minFac_dvd d).trans hdvd
  have hpr : d.minFac.Prime := Nat.minFac_prime hd.ne'
  exact (Nat.minFac_le_of_dvd hpr.two_le hmin).trans (Nat.minFac_le (by omega))

theorem companionPrimeParam_prime [Nontrivial G] :
    (companionPrimeParam G).Prime := by
  unfold companionPrimeParam
  dsimp only
  split_ifs with hcube hpFree
  · exact smallestPrimeDivisor_prime
  · exact Nat.minFac_prime hpFree.ne'
  · exact smallestPrimeDivisor_prime

theorem smallestPrimeDivisor_le_companionPrimeParam [Nontrivial G] :
    smallestPrimeDivisor G ≤ companionPrimeParam G := by
  unfold companionPrimeParam
  dsimp only
  split_ifs with hcube hpFree
  · exact le_rfl
  · have hpFreeDvd :
        Fintype.card G / (smallestPrimeDivisor G) ^
          (Fintype.card G).factorization (smallestPrimeDivisor G) ∣ Fintype.card G :=
      Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _)
    have hqDvd :
        (Fintype.card G / (smallestPrimeDivisor G) ^
          (Fintype.card G).factorization (smallestPrimeDivisor G)).minFac ∣ Fintype.card G :=
      (Nat.minFac_dvd _).trans hpFreeDvd
    exact smallestPrimeDivisor_le_of_dvd (Nat.minFac_prime hpFree.ne').one_lt hqDvd
  · exact le_rfl

/-- For a finite non-abelian group `G` with `¬ p ^ 3 ∣ |G|`, the `p`-free part of `|G|` is strictly
greater than `1` (since every group of order `1`, `p`, or `p ^ 2` is abelian). -/
theorem one_lt_pFree_of_not_primeCube_dvd (hG : ¬ IsMulCommutative G)
    (hcube : ¬ smallestPrimeDivisor G ^ 3 ∣ Fintype.card G) :
    1 < Fintype.card G /
      smallestPrimeDivisor G ^ (Fintype.card G).factorization (smallestPrimeDivisor G) := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  set p := smallestPrimeDivisor G
  set k := (Fintype.card G).factorization p
  set m := Fintype.card G / p ^ k
  have hp : p.Prime := smallestPrimeDivisor_prime
  have hord : p ^ k ∣ Fintype.card G := Nat.ordProj_dvd _ _
  have hmul : p ^ k * m = Fintype.card G := Nat.mul_div_cancel' hord
  have hmpos : 0 < m := by
    by_contra hmZero
    have : m = 0 := Nat.eq_zero_of_not_pos hmZero
    rw [this, mul_zero] at hmul
    exact Fintype.card_ne_zero hmul.symm
  have hk_lt : k < 3 := by
    by_contra hk_ge
    have hk_ge' : 3 ≤ k := Nat.le_of_not_lt hk_ge
    exact hcube ((Nat.pow_dvd_pow p hk_ge').trans hord)
  by_contra hm_le
  have hm_eq : m = 1 := le_antisymm (Nat.le_of_not_lt hm_le) hmpos
  rw [hm_eq, mul_one] at hmul
  have hcard : Nat.card G = p ^ k := by rw [Nat.card_eq_fintype_card, hmul]
  have _ : Fact p.Prime := ⟨hp⟩
  interval_cases k
  · rw [pow_zero] at hmul
    have := Fintype.one_lt_card (α := G)
    omega
  · rw [pow_one] at hcard
    have _ : IsCyclic G := isCyclic_of_prime_card hcard
    exact hG inferInstance
  · exact hG (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard)

theorem companionPrimeParam_eq_of_primeCube_dvd
    (hcube : smallestPrimeDivisor G ^ 3 ∣ Fintype.card G) :
    companionPrimeParam G = smallestPrimeDivisor G := by
  simp [companionPrimeParam, hcube]

theorem companionPrimeParam_eq_of_not_primeCube_dvd (hG : ¬ IsMulCommutative G)
    (hcube : ¬ smallestPrimeDivisor G ^ 3 ∣ Fintype.card G) :
    companionPrimeParam G =
      (Fintype.card G /
        smallestPrimeDivisor G ^ (Fintype.card G).factorization (smallestPrimeDivisor G)).minFac := by
  have hm := one_lt_pFree_of_not_primeCube_dvd hG hcube
  simp [companionPrimeParam, hcube, hm]

theorem smallestPrimeDivisor_lt_companionPrimeParam_of_not_primeCube_dvd
    (hG : ¬ IsMulCommutative G) (hcube : ¬ smallestPrimeDivisor G ^ 3 ∣ Fintype.card G) :
    smallestPrimeDivisor G < companionPrimeParam G := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  have hle : smallestPrimeDivisor G ≤ companionPrimeParam G :=
    smallestPrimeDivisor_le_companionPrimeParam
  have hne : smallestPrimeDivisor G ≠ companionPrimeParam G := by
    rw [companionPrimeParam_eq_of_not_primeCube_dvd hG hcube]
    intro heq
    set m := Fintype.card G /
      smallestPrimeDivisor G ^ (Fintype.card G).factorization (smallestPrimeDivisor G)
    have hcop : ¬ smallestPrimeDivisor G ∣ m :=
      Nat.not_dvd_ordCompl smallestPrimeDivisor_prime Fintype.card_ne_zero
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    rw [← heq] at hdvd
    exact hcop hdvd
  exact lt_of_le_of_ne hle hne

theorem companionPrimeParam_dvd_card_of_not_isMulCommutative (hG : ¬ IsMulCommutative G) :
    companionPrimeParam G ∣ Fintype.card G := by
  by_cases hcube : smallestPrimeDivisor G ^ 3 ∣ Fintype.card G
  · rw [companionPrimeParam_eq_of_primeCube_dvd hcube]
    exact smallestPrimeDivisor_dvd_card G
  · rw [companionPrimeParam_eq_of_not_primeCube_dvd hG hcube]
    exact (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _))

/-- If `G` is non-abelian and `¬ p ^ 3 ∣ |G|`, then any divisor `d > 1` of `|G|` not divisible
by `p` satisfies `companionPrimeParam G ≤ d`. -/
theorem companionPrimeParam_le_of_dvd_of_not_dvd (hG : ¬ IsMulCommutative G)
    (hcube : ¬ smallestPrimeDivisor G ^ 3 ∣ Fintype.card G) {d : ℕ}
    (hd : 1 < d) (hdvd : d ∣ Fintype.card G) (hndvd : ¬ smallestPrimeDivisor G ∣ d) :
    companionPrimeParam G ≤ d := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  rw [companionPrimeParam_eq_of_not_primeCube_dvd hG hcube]
  set p := smallestPrimeDivisor G
  set k := (Fintype.card G).factorization p
  set m := Fintype.card G / p ^ k
  have hp : p.Prime := smallestPrimeDivisor_prime
  have hcop : Nat.Coprime d (p ^ k) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  have hdvd_mul : d ∣ p ^ k * m := by
    rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)]
  have hdvd_m : d ∣ m := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hmin_dvd : d.minFac ∣ m := (Nat.minFac_dvd d).trans hdvd_m
  exact (Nat.minFac_le_of_dvd (Nat.minFac_prime hd.ne').two_le hmin_dvd).trans
    (Nat.minFac_le (by omega))

theorem primePair_mul_dvd_card_of_not_isMulCommutative (hG : ¬ IsMulCommutative G) :
    smallestPrimeDivisor G * companionPrimeParam G ∣ Fintype.card G := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  by_cases hcube : smallestPrimeDivisor G ^ 3 ∣ Fintype.card G
  · rw [companionPrimeParam_eq_of_primeCube_dvd hcube]
    have hsq : smallestPrimeDivisor G * smallestPrimeDivisor G ∣ smallestPrimeDivisor G ^ 3 := by
      refine ⟨smallestPrimeDivisor G, ?_⟩
      ring
    exact hsq.trans hcube
  · have hlt := smallestPrimeDivisor_lt_companionPrimeParam_of_not_primeCube_dvd hG hcube
    have hcop : Nat.Coprime (smallestPrimeDivisor G) (companionPrimeParam G) :=
      (Nat.coprime_primes smallestPrimeDivisor_prime companionPrimeParam_prime).mpr hlt.ne
    exact hcop.mul_dvd_of_dvd_of_dvd (smallestPrimeDivisor_dvd_card G)
      (companionPrimeParam_dvd_card_of_not_isMulCommutative hG)

theorem primePair_mul_dvd_boundNum_of_not_isMulCommutative (hG : ¬ IsMulCommutative G) :
    smallestPrimeDivisor G * companionPrimeParam G ∣
      (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G :=
  dvd_mul_of_dvd_right (primePair_mul_dvd_card_of_not_isMulCommutative hG) _

end PrimeParameters

section RationalEquivalence

/-- Natural-number equality `p * q * k = (p + q - 1) * n` is equivalent to the rational
equation `k = ((p + q - 1) / (p * q)) * n` whenever `1 ≤ p` and `1 ≤ q`. -/
theorem mul_eq_bound_iff_rat {p q k n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    p * q * k = (p + q - 1) * n ↔
      (k : ℚ) = (((p : ℚ) + (q : ℚ) - 1) / ((p : ℚ) * (q : ℚ))) * (n : ℚ) := by
  have hpq_pos : (0 : ℚ) < (p : ℚ) * (q : ℚ) := by positivity
  have hsub : ((p + q - 1 : ℕ) : ℚ) = (p : ℚ) + (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p + q), Nat.cast_add, Nat.cast_one]
  constructor
  · intro h
    have hq_eq : ((p * q * k : ℕ) : ℚ) = (((p + q - 1) * n : ℕ) : ℚ) := by exact_mod_cast h
    push_cast [hsub] at hq_eq
    rw [div_mul_eq_mul_div, eq_div_iff hpq_pos.ne']
    linarith
  · intro h
    rw [div_mul_eq_mul_div, eq_div_iff hpq_pos.ne'] at h
    have hcast : ((p * q * k : ℕ) : ℚ) = (((p + q - 1) * n : ℕ) : ℚ) := by
      push_cast [hsub]
      linarith
    exact_mod_cast hcast

/-- Natural-number inequality `p * q * k ≤ (p + q - 1) * n` is equivalent to the rational
inequality `k ≤ ((p + q - 1) / (p * q)) * n` whenever `1 ≤ p` and `1 ≤ q`. -/
theorem mul_le_bound_iff_rat {p q k n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    p * q * k ≤ (p + q - 1) * n ↔
      (k : ℚ) ≤ (((p : ℚ) + (q : ℚ) - 1) / ((p : ℚ) * (q : ℚ))) * (n : ℚ) := by
  have hpq_pos : (0 : ℚ) < (p : ℚ) * (q : ℚ) := by positivity
  have hsub : ((p + q - 1 : ℕ) : ℚ) = (p : ℚ) + (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p + q), Nat.cast_add, Nat.cast_one]
  constructor
  · intro h
    have hq_le : ((p * q * k : ℕ) : ℚ) ≤ (((p + q - 1) * n : ℕ) : ℚ) := by exact_mod_cast h
    push_cast [hsub] at hq_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hpq_pos]
    linarith
  · intro h
    rw [div_mul_eq_mul_div, le_div_iff₀ hpq_pos] at h
    have hcast : ((p * q * k : ℕ) : ℚ) ≤ (((p + q - 1) * n : ℕ) : ℚ) := by
      push_cast [hsub]
      linarith
    exact_mod_cast hcast

/-- Strict natural-number inequality `(p + q - 1) * n < p * q * k` is equivalent to the strict
rational inequality `((p + q - 1) / (p * q)) * n < k` whenever `1 ≤ p` and `1 ≤ q`. -/
theorem bound_lt_mul_iff_rat {p q k n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (p + q - 1) * n < p * q * k ↔
      (((p : ℚ) + (q : ℚ) - 1) / ((p : ℚ) * (q : ℚ))) * (n : ℚ) < (k : ℚ) := by
  rw [← not_le, ← not_le, mul_le_bound_iff_rat hp hq]

/-- When `p * q ∣ (p + q - 1) * n` with `1 ≤ p` and `1 ≤ q`, exact multiplication equality
`p * q * k = (p + q - 1) * n` is equivalent to integer division equality
`k = (p + q - 1) * n / (p * q)`. -/
theorem mul_eq_bound_iff_div {p q k n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hdvd : p * q ∣ (p + q - 1) * n) :
    p * q * k = (p + q - 1) * n ↔ k = (p + q - 1) * n / (p * q) := by
  have hpq_pos : 0 < p * q := Nat.mul_pos hp hq
  constructor
  · intro h
    rw [← h, Nat.mul_div_cancel_left _ hpq_pos]
  · intro h
    rw [h, Nat.mul_div_cancel' hdvd]

end RationalEquivalence

end BiTwistedConjugacyUpperBound
