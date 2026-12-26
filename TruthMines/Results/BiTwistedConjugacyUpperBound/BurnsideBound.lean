module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TruthMines.Results.BiTwistedConjugacyUpperBound.Defs

/-!
# Burnside Formula, Dominance Inequality, and Central-Image Obstruction

This module establishes the elementary counting identities and obstructions for bi-twisted
conjugacy in finite groups:

1. Exact Burnside formula `|G| * R(φ, ψ) = ∑ g : G, Nat.card { x : G // φ g * x * (ψ g)⁻¹ = x }`.
2. Fixed-point dominance `R(φ, ψ) ≤ R(φ, φ)` and `R(φ, ψ) ≤ R(ψ, ψ)` with zero character theory,
   by exhibiting explicit bijections between nonempty bi-twisted fixed-point sets and centralizers.
3. Exact central-image index formula: if `φ.range ≤ Z(G)` and `ψ.range ≤ Z(G)`, then
   `g ↦ φ g * (ψ g)⁻¹` is a homomorphism whose range has index `R(φ, ψ)` in `G`, so
   `R(φ, ψ) ∣ |G|`.
4. Immediate corollary: no nontrivial finite abelian group attains the prime-pair bound
   `p * q * R(φ, ψ) = (p + q - 1) * |G|` (and no pair of central-image endomorphisms attains it
   for any `2 ≤ p ≤ q` with `Nontrivial G → p ≤ smallestPrimeDivisor G`).
5. Subgroup conjugation orbit identity
   `Nat.card H * subgroupConjOrbits H = ∑ g : G, Nat.card ((Subgroup.centralizer {g}).subgroupOf H)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BiTwistedConjugacyUpperBound

universe u

section BurnsideAndDominance

variable {G : Type u} [Group G] [Fintype G]

/-- Burnside's formula for the Reidemeister number of a pair of endomorphisms `φ, ψ : G →* G`. -/
theorem card_mul_reidemeisterNumber (φ ψ : G →* G) :
    Fintype.card G * reidemeisterNumber φ ψ =
      ∑ g : G, Nat.card { x : G // φ g * x * (ψ g)⁻¹ = x } := by
  classical
  let _ : MulAction G G := biTwistedMulAction φ ψ
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G G
  have hquot :
      Fintype.card (MulAction.orbitRel.Quotient G G) = reidemeisterNumber φ ψ := by
    rw [← Nat.card_eq_fintype_card]
    unfold reidemeisterNumber BiTwistedClasses MulAction.orbitRel.Quotient
    rw [biTwistedSetoid_eq_orbitRel φ ψ]
  rw [hquot, mul_comm] at hburn
  rw [← hburn]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)

/-- For every `g : G`, the bi-twisted fixed-point set `{ x : G // φ g * x * (ψ g)⁻¹ = x }` has
cardinality at most the centralizer size `Nat.card { x : G // φ g * x * (φ g)⁻¹ = x }`. -/
theorem card_biTwistedFixed_le_left (φ ψ : G →* G) (g : G) :
    Nat.card { x : G // φ g * x * (ψ g)⁻¹ = x } ≤
      Nat.card { x : G // φ g * x * (φ g)⁻¹ = x } := by
  by_cases hne : Nonempty { x : G // φ g * x * (ψ g)⁻¹ = x }
  · obtain ⟨⟨xFix, hxFix⟩⟩ := hne
    have hmul : φ g * xFix = xFix * ψ g := eq_mul_of_mul_inv_eq hxFix
    have heq : { x : G // φ g * x * (ψ g)⁻¹ = x } ≃ { x : G // φ g * x * (φ g)⁻¹ = x } :=
      { toFun := fun ⟨x, hx⟩ => ⟨x * xFix⁻¹, by
          have hxm : φ g * x = x * ψ g := eq_mul_of_mul_inv_eq hx
          apply mul_inv_eq_of_eq_mul
          calc φ g * (x * xFix⁻¹) = (φ g * x) * xFix⁻¹ := (mul_assoc _ _ _).symm
            _ = (x * ψ g) * xFix⁻¹ := by rw [hxm]
            _ = x * (xFix⁻¹ * (φ g * xFix)) * xFix⁻¹ := by
                rw [hmul, inv_mul_cancel_left]
            _ = x * xFix⁻¹ * φ g := by simp [mul_assoc]⟩
        invFun := fun ⟨y, hy⟩ => ⟨y * xFix, by
          have hym : φ g * y = y * φ g := eq_mul_of_mul_inv_eq hy
          apply mul_inv_eq_of_eq_mul
          calc φ g * (y * xFix) = (φ g * y) * xFix := (mul_assoc _ _ _).symm
            _ = (y * φ g) * xFix := by rw [hym]
            _ = y * (φ g * xFix) := mul_assoc _ _ _
            _ = y * (xFix * ψ g) := by rw [hmul]
            _ = y * xFix * ψ g := (mul_assoc _ _ _).symm⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (by simp)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (by simp) }
    exact (Nat.card_congr heq).le
  · rw [not_nonempty_iff] at hne
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact Nat.zero_le _

/-- For every `g : G`, the bi-twisted fixed-point set `{ x : G // φ g * x * (ψ g)⁻¹ = x }` has
cardinality at most the centralizer size `Nat.card { x : G // ψ g * x * (ψ g)⁻¹ = x }`. -/
theorem card_biTwistedFixed_le_right (φ ψ : G →* G) (g : G) :
    Nat.card { x : G // φ g * x * (ψ g)⁻¹ = x } ≤
      Nat.card { x : G // ψ g * x * (ψ g)⁻¹ = x } := by
  by_cases hne : Nonempty { x : G // φ g * x * (ψ g)⁻¹ = x }
  · obtain ⟨⟨xFix, hxFix⟩⟩ := hne
    have hmul : φ g * xFix = xFix * ψ g := eq_mul_of_mul_inv_eq hxFix
    have heq : { x : G // φ g * x * (ψ g)⁻¹ = x } ≃ { x : G // ψ g * x * (ψ g)⁻¹ = x } :=
      { toFun := fun ⟨x, hx⟩ => ⟨xFix⁻¹ * x, by
          have hxm : φ g * x = x * ψ g := eq_mul_of_mul_inv_eq hx
          apply mul_inv_eq_of_eq_mul
          calc ψ g * (xFix⁻¹ * x) = (xFix⁻¹ * (xFix * ψ g)) * (xFix⁻¹ * x) := by
                rw [inv_mul_cancel_left]
            _ = (xFix⁻¹ * (φ g * xFix)) * (xFix⁻¹ * x) := by rw [← hmul]
            _ = xFix⁻¹ * (φ g * x) := by simp [mul_assoc]
            _ = xFix⁻¹ * (x * ψ g) := by rw [hxm]
            _ = xFix⁻¹ * x * ψ g := (mul_assoc _ _ _).symm⟩
        invFun := fun ⟨y, hy⟩ => ⟨xFix * y, by
          have hym : ψ g * y = y * ψ g := eq_mul_of_mul_inv_eq hy
          apply mul_inv_eq_of_eq_mul
          calc φ g * (xFix * y) = (φ g * xFix) * y := (mul_assoc _ _ _).symm
            _ = (xFix * ψ g) * y := by rw [hmul]
            _ = xFix * (ψ g * y) := mul_assoc _ _ _
            _ = xFix * (y * ψ g) := by rw [hym]
            _ = xFix * y * ψ g := (mul_assoc _ _ _).symm⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (by simp)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (by simp) }
    exact (Nat.card_congr heq).le
  · rw [not_nonempty_iff] at hne
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact Nat.zero_le _

/-- Elementary dominance inequality: `R(φ, ψ) ≤ R(φ, φ)`. -/
theorem reidemeisterNumber_le_self_left (φ ψ : G →* G) :
    reidemeisterNumber φ ψ ≤ reidemeisterNumber φ φ := by
  have hmul : Fintype.card G * reidemeisterNumber φ ψ ≤
      Fintype.card G * reidemeisterNumber φ φ := by
    rw [card_mul_reidemeisterNumber φ ψ, card_mul_reidemeisterNumber φ φ]
    exact Finset.sum_le_sum fun g _ => card_biTwistedFixed_le_left φ ψ g
  exact Nat.le_of_mul_le_mul_left hmul Fintype.card_pos

/-- Elementary dominance inequality: `R(φ, ψ) ≤ R(ψ, ψ)`. -/
theorem reidemeisterNumber_le_self_right (φ ψ : G →* G) :
    reidemeisterNumber φ ψ ≤ reidemeisterNumber ψ ψ := by
  have hmul : Fintype.card G * reidemeisterNumber φ ψ ≤
      Fintype.card G * reidemeisterNumber ψ ψ := by
    rw [card_mul_reidemeisterNumber φ ψ, card_mul_reidemeisterNumber ψ ψ]
    exact Finset.sum_le_sum fun g _ => card_biTwistedFixed_le_right φ ψ g
  exact Nat.le_of_mul_le_mul_left hmul Fintype.card_pos

theorem reidemeisterNumber_le_subgroupConjOrbits_left (φ ψ : G →* G) :
    reidemeisterNumber φ ψ ≤ subgroupConjOrbits φ.range := by
  rw [← reidemeisterNumber_self_eq_subgroupConjOrbits]
  exact reidemeisterNumber_le_self_left φ ψ

theorem reidemeisterNumber_le_subgroupConjOrbits_right (φ ψ : G →* G) :
    reidemeisterNumber φ ψ ≤ subgroupConjOrbits ψ.range := by
  rw [← reidemeisterNumber_self_eq_subgroupConjOrbits]
  exact reidemeisterNumber_le_self_right φ ψ

/-- Orbit-counting identity for a subgroup `H ≤ G` acting by conjugation on `G`:
`Nat.card H * subgroupConjOrbits H = ∑ g : G, Nat.card ((Subgroup.centralizer {g}).subgroupOf H)`. -/
theorem card_subgroup_mul_subgroupConjOrbits (H : Subgroup G) :
    Nat.card H * subgroupConjOrbits H =
      ∑ g : G, Nat.card ((Subgroup.centralizer ({g} : Set G)).subgroupOf H) := by
  classical
  let _ : MulAction H G := subgroupConjMulAction H
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H G
  have hquot :
      Fintype.card (MulAction.orbitRel.Quotient H G) = subgroupConjOrbits H := by
    rw [← Nat.card_eq_fintype_card, subgroupConjOrbits_eq_card_orbitRelQuotient]
  rw [hquot, mul_comm, ← Nat.card_eq_fintype_card] at hburn
  rw [← hburn]
  have hlhs :
      ∑ h : H, Fintype.card (MulAction.fixedBy G h) =
        ∑ h : H, ∑ g : G, if (h : G) * g * (h : G)⁻¹ = g then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun h _ => ?_
    have hcard :
        Fintype.card (MulAction.fixedBy G h) =
          (Finset.univ.filter fun g : G => (h : G) * g * (h : G)⁻¹ = g).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨g, hg⟩ => ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
          invFun := fun ⟨g, hg⟩ => ⟨g, (Finset.mem_filter.mp hg).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard, Finset.card_filter]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨h, hh⟩ => ⟨h, ?_⟩
      invFun := fun ⟨h, hh⟩ => ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  · have hfix : (h : G) * g * (h : G)⁻¹ = g := (Finset.mem_filter.mp hh).2
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact (eq_mul_of_mul_inv_eq hfix).symm
  · rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff] at hh
    have hcomm := hh g (Set.mem_singleton g)
    exact mul_inv_eq_of_eq_mul hcomm.symm

end BurnsideAndDominance

section CentralImageObstruction

variable {G : Type u} [Group G]

/-- When `ψ.range ≤ Z(G)`, the difference map `g ↦ φ g * (ψ g)⁻¹` is a
group homomorphism `G →* G`. -/
def centralDiffHom (φ ψ : G →* G) (hψ : ψ.range ≤ Subgroup.center G) : G →* G where
  toFun g := φ g * (ψ g)⁻¹
  map_one' := by simp
  map_mul' a b := by
    have hψa : (ψ a)⁻¹ ∈ Subgroup.center G := (Subgroup.center G).inv_mem (hψ ⟨a, rfl⟩)
    have hcommPhi : φ b * (ψ a)⁻¹ = (ψ a)⁻¹ * φ b :=
      Subgroup.mem_center_iff.mp hψa (φ b)
    have hcommPsi : (ψ b)⁻¹ * (ψ a)⁻¹ = (ψ a)⁻¹ * (ψ b)⁻¹ :=
      Subgroup.mem_center_iff.mp hψa (ψ b)⁻¹
    calc φ (a * b) * (ψ (a * b))⁻¹
        = φ a * φ b * ((ψ b)⁻¹ * (ψ a)⁻¹) := by simp [mul_assoc]
      _ = φ a * (φ b * ((ψ a)⁻¹ * (ψ b)⁻¹)) := by rw [hcommPsi, mul_assoc]
      _ = φ a * ((φ b * (ψ a)⁻¹) * (ψ b)⁻¹) := by rw [mul_assoc (φ b)]
      _ = φ a * (((ψ a)⁻¹ * φ b) * (ψ b)⁻¹) := by rw [hcommPhi]
      _ = (φ a * (ψ a)⁻¹) * (φ b * (ψ b)⁻¹) := by simp [mul_assoc]

/-- For central-image endomorphisms `φ, ψ`, the `(φ, ψ)`-twisted conjugacy classes coincide
with the left cosets of `(centralDiffHom φ ψ hψ).range`. -/
theorem biTwistedSetoid_eq_leftRel_of_range_le_center (φ ψ : G →* G)
    (hφ : φ.range ≤ Subgroup.center G) (hψ : ψ.range ≤ Subgroup.center G) :
    biTwistedSetoid φ ψ = QuotientGroup.leftRel (centralDiffHom φ ψ hψ).range := by
  ext x y
  rw [QuotientGroup.leftRel_apply]
  change BiTwistedConjRel φ ψ x y ↔ x⁻¹ * y ∈ (centralDiffHom φ ψ hψ).range
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    have hφg : φ g ∈ Subgroup.center G := hφ ⟨g, rfl⟩
    have hcomm_x : x * φ g = φ g * x := Subgroup.mem_center_iff.mp hφg x
    change φ g * (ψ g)⁻¹ = x⁻¹ * (φ g * x * (ψ g)⁻¹)
    rw [← hcomm_x]
    simp [mul_assoc]
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    have hφg : φ g ∈ Subgroup.center G := hφ ⟨g, rfl⟩
    have hcomm_x : x * φ g = φ g * x := Subgroup.mem_center_iff.mp hφg x
    have hg' : φ g * (ψ g)⁻¹ = x⁻¹ * y := hg
    calc y = x * (x⁻¹ * y) := by simp
      _ = x * (φ g * (ψ g)⁻¹) := by rw [← hg']
      _ = (x * φ g) * (ψ g)⁻¹ := (mul_assoc _ _ _).symm
      _ = φ g * x * (ψ g)⁻¹ := by rw [hcomm_x]

/-- If `φ.range ≤ Z(G)` and `ψ.range ≤ Z(G)`, then `R(φ, ψ)` equals the index of the range
of `g ↦ φ g * (ψ g)⁻¹`. -/
theorem reidemeisterNumber_eq_index_of_range_le_center (φ ψ : G →* G)
    (hφ : φ.range ≤ Subgroup.center G) (hψ : ψ.range ≤ Subgroup.center G) :
    reidemeisterNumber φ ψ = (centralDiffHom φ ψ hψ).range.index := by
  unfold reidemeisterNumber BiTwistedClasses Subgroup.index
  rw [biTwistedSetoid_eq_leftRel_of_range_le_center φ ψ hφ hψ]
  rfl

/-- If `φ = ψ` and `φ.range ≤ Z(G)`, then `R(φ, ψ) = |G|`. -/
theorem reidemeisterNumber_eq_card_of_eq_of_range_le_center [Fintype G] (φ ψ : G →* G)
    (heq : φ = ψ) (hφ : φ.range ≤ Subgroup.center G) :
    reidemeisterNumber φ ψ = Fintype.card G := by
  subst heq
  rw [reidemeisterNumber_eq_index_of_range_le_center φ φ hφ hφ]
  have hbot : (centralDiffHom φ φ hφ).range = ⊥ := by
    ext z
    simp [centralDiffHom, eq_comm]
  rw [hbot, Subgroup.index_bot, Nat.card_eq_fintype_card]

/-- If `φ.range ≤ Z(G)` and `ψ.range ≤ Z(G)`, then `R(φ, ψ) ∣ |G|`. -/
theorem reidemeisterNumber_dvd_card_of_range_le_center [Fintype G] (φ ψ : G →* G)
    (hφ : φ.range ≤ Subgroup.center G) (hψ : ψ.range ≤ Subgroup.center G) :
    reidemeisterNumber φ ψ ∣ Fintype.card G := by
  rw [reidemeisterNumber_eq_index_of_range_le_center φ ψ hφ hψ, ← Nat.card_eq_fintype_card]
  exact Subgroup.index_dvd_card (centralDiffHom φ ψ hψ).range

/-- If `φ.range ≤ Z(G)` and `ψ.range ≤ Z(G)`, then `R(φ, ψ) = |G|` if and only if `φ = ψ`. -/
theorem reidemeisterNumber_eq_card_iff_eq_of_range_le_center [Fintype G] (φ ψ : G →* G)
    (hφ : φ.range ≤ Subgroup.center G) (hψ : ψ.range ≤ Subgroup.center G) :
    reidemeisterNumber φ ψ = Fintype.card G ↔ φ = ψ := by
  constructor
  · intro hcard
    rw [reidemeisterNumber_eq_index_of_range_le_center φ ψ hφ hψ] at hcard
    have hmul := Subgroup.card_mul_index (centralDiffHom φ ψ hψ).range
    rw [hcard, Nat.card_eq_fintype_card (α := G)] at hmul
    have hrange_one : Nat.card (centralDiffHom φ ψ hψ).range = 1 :=
      Nat.eq_of_mul_eq_mul_right Fintype.card_pos (hmul.trans (one_mul _).symm)
    have hbot : (centralDiffHom φ ψ hψ).range = ⊥ :=
      Subgroup.eq_bot_of_card_eq _ hrange_one
    ext g
    have hmem : centralDiffHom φ ψ hψ g ∈ (⊥ : Subgroup G) := hbot ▸ ⟨g, rfl⟩
    rw [Subgroup.mem_bot] at hmem
    exact mul_inv_eq_one.mp hmem
  · intro heq
    exact reidemeisterNumber_eq_card_of_eq_of_range_le_center φ ψ heq hφ

/-- Arithmetic obstruction: no divisor `k` of `|G|` satisfies `p * q * k = (p + q - 1) * |G|`
when `2 ≤ p ≤ q` and (for nontrivial `G`) `p ≤ smallestPrimeDivisor G`. -/
theorem not_mul_eq_bound_of_dvd_card [Fintype G] {p q k : ℕ}
    (hp : 2 ≤ p) (hpq : p ≤ q) (hple : Nontrivial G → p ≤ smallestPrimeDivisor G)
    (hdvd : k ∣ Fintype.card G) :
    p * q * k ≠ (p + q - 1) * Fintype.card G := by
  intro heq
  obtain ⟨m, hm⟩ := hdvd
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hkpos : 0 < k := by
    by_contra hkZero
    have : k = 0 := by omega
    rw [this, zero_mul] at hm
    omega
  by_cases hmOne : m = 1
  · rw [hmOne, mul_one] at hm
    rw [hm] at heq
    have hcancel : p * q = p + q - 1 := Nat.eq_of_mul_eq_mul_right hkpos heq
    have hge : p + q ≤ p * q := by nlinarith
    omega
  · have hm_gt : 1 < m := by
      by_contra hle
      have : m = 0 := by omega
      rw [this, mul_zero] at hm
      omega
    have _ : Nontrivial G := by
      rw [← Fintype.one_lt_card_iff_nontrivial]
      have : 1 * 1 < k * m := Nat.mul_lt_mul_of_le_of_lt hkpos hm_gt hkpos
      omega
    have hm_dvd : m ∣ Fintype.card G := ⟨k, by rw [hm, mul_comm]⟩
    have hp_le_m : p ≤ m :=
      (hple inferInstance).trans (smallestPrimeDivisor_le_of_dvd hm_gt hm_dvd)
    have hlt : p * q * k < (p + q - 1) * Fintype.card G := by
      rw [hm]
      have hmulLe : p * q * k ≤ m * q * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_right q hp_le_m)
      have hrearr : m * q * k = q * (k * m) := by ring
      have hqLt : q < p + q - 1 := by omega
      have hmulLt : q * (k * m) < (p + q - 1) * (k * m) :=
        Nat.mul_lt_mul_of_pos_right hqLt (by rw [← hm]; exact hpos)
      omega
    omega

/-- Strict upper bound for distinct central-image endomorphisms `φ ≠ ψ`. -/
theorem mul_lt_bound_of_range_le_center_of_ne [Fintype G] (φ ψ : G →* G)
    (hφ : φ.range ≤ Subgroup.center G) (hψ : ψ.range ≤ Subgroup.center G) (hne : φ ≠ ψ)
    {p q : ℕ} (hp : 2 ≤ p) (hple : p ≤ smallestPrimeDivisor G) :
    p * q * reidemeisterNumber φ ψ < (p + q - 1) * Fintype.card G := by
  have hdvd := reidemeisterNumber_dvd_card_of_range_le_center φ ψ hφ hψ
  obtain ⟨m, hm⟩ := hdvd
  have hne_card : reidemeisterNumber φ ψ ≠ Fintype.card G :=
    fun h => hne ((reidemeisterNumber_eq_card_iff_eq_of_range_le_center φ ψ hφ hψ).mp h)
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hm_gt : 1 < m := by
    by_contra hle
    have hmZeroOrOne : m = 0 ∨ m = 1 := by omega
    rcases hmZeroOrOne with rfl | rfl
    · rw [mul_zero] at hm; omega
    · rw [mul_one] at hm; exact hne_card hm.symm
  have hm_dvd : m ∣ Fintype.card G := ⟨reidemeisterNumber φ ψ, by rw [hm, mul_comm]⟩
  have hp_le_m : p ≤ m := hple.trans (smallestPrimeDivisor_le_of_dvd hm_gt hm_dvd)
  rw [hm]
  have hmulLe : p * q * reidemeisterNumber φ ψ ≤ m * q * reidemeisterNumber φ ψ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right q hp_le_m)
  have hrearr : m * q * reidemeisterNumber φ ψ = q * (reidemeisterNumber φ ψ * m) := by ring
  have hqLt : q < p + q - 1 := by omega
  have hmulLt : q * (reidemeisterNumber φ ψ * m) <
      (p + q - 1) * (reidemeisterNumber φ ψ * m) :=
    Nat.mul_lt_mul_of_pos_right hqLt (by rw [← hm]; exact hpos)
  omega

/-- No pair of central-image endomorphisms attains `p * q * R(φ, ψ) = (p + q - 1) * |G|`. -/
theorem central_images_not_attains_bound [Fintype G] (φ ψ : G →* G)
    (hφ : φ.range ≤ Subgroup.center G) (hψ : ψ.range ≤ Subgroup.center G)
    {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hple : Nontrivial G → p ≤ smallestPrimeDivisor G) :
    p * q * reidemeisterNumber φ ψ ≠ (p + q - 1) * Fintype.card G :=
  not_mul_eq_bound_of_dvd_card hp hpq hple
    (reidemeisterNumber_dvd_card_of_range_le_center φ ψ hφ hψ)

/-- No finite abelian group attains `p * q * R(φ, ψ) = (p + q - 1) * |G|` for any `2 ≤ p ≤ q`
with `p ≤ smallestPrimeDivisor G` (when `G` is nontrivial). -/
theorem abelian_not_attains_bound [Fintype G] (hG : IsMulCommutative G) (φ ψ : G →* G)
    {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hple : Nontrivial G → p ≤ smallestPrimeDivisor G) :
    p * q * reidemeisterNumber φ ψ ≠ (p + q - 1) * Fintype.card G := by
  have hcenter : Subgroup.center G = ⊤ := by
    ext x
    simp only [Subgroup.mem_center_iff, Subgroup.mem_top, iff_true]
    intro y
    exact hG.is_comm.comm y x
  have hφ : φ.range ≤ Subgroup.center G := by rw [hcenter]; exact le_top
  have hψ : ψ.range ≤ Subgroup.center G := by rw [hcenter]; exact le_top
  exact central_images_not_attains_bound φ ψ hφ hψ hp hpq hple

/-- No nontrivial finite abelian group attains the prime-pair bound
`p * q * R(φ, ψ) = (p + q - 1) * |G|`. -/
theorem abelian_not_attains_primePair_bound [Fintype G] [Nontrivial G]
    (hG : IsMulCommutative G) (φ ψ : G →* G) :
    smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber φ ψ ≠
      (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G :=
  abelian_not_attains_bound hG φ ψ smallestPrimeDivisor_prime.two_le
    smallestPrimeDivisor_le_companionPrimeParam (fun _ => le_rfl)

end CentralImageObstruction

end TruthMines.Results.BiTwistedConjugacyUpperBound

end
