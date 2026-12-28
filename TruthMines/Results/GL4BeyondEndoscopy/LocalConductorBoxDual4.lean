-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalConductorUnitMean4
public import TruthMines.Results.GL4BeyondEndoscopy.FiniteConductorRelativeMass4

/-! # Complementary valuation boxes under actual finite duality -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => (monogenicLocalProductIntegers4 P v)
local notation "q" => v.asIdeal.absNorm
attribute [local instance] Place.Above.finite

@[reducible] local instance localAboveNormedAlgebraBoxDual4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

@[reducible] local instance localProductAlgebraBoxDual4 : Algebra F B :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "G" => (Z ⧸ C₀)
local notation "d" => localConductorValuations4 P v hP
local notation "T" => (LocalConductorBox4 P v hP)
local notation "L" => localGorensteinPair4 P v hP

/-- Annihilator in the actual finite quotient. -/
abbrev localConductorAnnihilator4 (H : AddSubgroup G) : AddSubgroup G :=
  conductorAnnihilator4 (localConductorCharacter4 P v hP)
    (localConductorPair4_comm P v hP) H

theorem localConductorAnnihilator4_card (H : AddSubgroup G) :
    Nat.card (localConductorAnnihilator4 P v hP H) * Nat.card H = Nat.card G := by
  let : Finite G := localGorensteinFiniteQuotient4 P v hP
  let : Fintype G := Fintype.ofFinite G
  have h := conductorAnnihilator4_card (localConductorCharacter4 P v hP)
    (localConductorPair4_comm P v hP) (localConductorCharacter4_eq_one_iff P v hP) H
  simpa only [← Nat.card_eq_fintype_card] using h

/-- Complementary genuine valuation boxes annihilate each other.
The coordinatewise products lie in the exact conductor. -/
theorem localConductorBoxDual4 (k : T) :
    localConductorAnnihilator4 P v hP (localConductorQuotientBox4 P v hP k) =
      localConductorQuotientBox4 P v hP (conductorBoxReverse4 d k) := by
  let H := localConductorQuotientBox4 P v hP k
  let K := localConductorQuotientBox4 P v hP (conductorBoxReverse4 d k)
  have hle : K ≤ localConductorAnnihilator4 P v hP H := by
    intro x hx y hy
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha := (localConductorQuotientBox4_mk_mem P v hP _ a).mp hx
    have hb := (localConductorQuotientBox4_mk_mem P v hP _ b).mp hy
    have hc : a*b ∈ C₀ := by
      rw [localConductorValuations4_spec,localValuationIdeal4_mem_iff]
      have ha' := (localValuationIdeal4_mem_iff P v _ a).mp ha
      have hb' := (localValuationIdeal4_mem_iff P v _ b).mp hb
      intro w
      rw [map_mul,Pi.mul_apply]
      have hpow : d w = (conductorBoxReverse4 d k w).val+(k w).val := by
        change d w = d w-(k w).val+(k w).val
        omega
      rw [hpow,pow_add]
      exact mul_dvd_mul (ha' w) (hb' w)
    change localConductorPair4 P v hP (Ideal.Quotient.mk C₀ a) (Ideal.Quotient.mk C₀ b) = 1
    rw [localConductorPair4_mk]
    apply (rationalPlacePsi4_eq_one v _).mpr
    exact localGorensteinLinear4_integral P v hP
      (localGorensteinConductor4_le_order P v hP hc)
  have hc := localConductorAnnihilator4_card P v hP H
  have hK : Nat.card K * Nat.card H = Nat.card G := by
    dsimp only [K,H]
    rw [localConductorQuotientBox4_card,localConductorQuotientBox4_card,
      localConductorQuotient4_card,←pow_add,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    change localProductInertiaDegree4 P v w * (d w-(d w-(k w).val))+
      localProductInertiaDegree4 P v w*(d w-(k w).val) = _
    rw [←mul_add]
    congr 1
    omega
  have hpos : 0 < Nat.card H := by
    dsimp only [H]
    rw [localConductorQuotientBox4_card]
    exact pow_pos (rationalLocalAbsNorm_prime4 v).pos _
  have he := Nat.eq_of_mul_eq_mul_right hpos (hc.trans hK.symm)
  let : Finite G := localGorensteinFiniteQuotient4 P v hP
  let : Finite (localConductorAnnihilator4 P v hP H) := Finite.of_injective Subtype.val Subtype.val_injective
  exact (AddSubgroup.eq_of_le_of_card_ge hle he.le).symm

/-- Dual box masses differ by the precise ratio of the cardinal of the
box and of the subgroup. -/
theorem localConductorBoxDual4_relativeMass (H : AddSubgroup G) (k : T) :
    localConductorRelativeBoxMass4 P v hP (localConductorAnnihilator4 P v hP H)
      (conductorBoxReverse4 d k) =
      localConductorRelativeBoxMass4 P v hP H k *
        ((Nat.card (localConductorQuotientBox4 P v hP k) : ℝ)/Nat.card H) := by
  let K := localConductorQuotientBox4 P v hP k
  let : Finite G := localGorensteinFiniteQuotient4 P v hP
  let : Fintype G := Fintype.ofFinite G
  let : Finite H := Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite K := Finite.of_injective Subtype.val Subtype.val_injective
  let : Nonempty H := ⟨⟨0,H.zero_mem⟩⟩
  let : Nonempty K := ⟨⟨0,K.zero_mem⟩⟩
  rw [localConductorRelativeBoxMass4,← localConductorBoxDual4 P v hP k]
  have hs := conductorAnnihilator4_relativeMass (localConductorCharacter4 P v hP)
    (localConductorPair4_comm P v hP) (localConductorCharacter4_eq_one_iff P v hP) H K
  change (Nat.card ↥(localConductorAnnihilator4 P v hP H ⊓
    localConductorAnnihilator4 P v hP K) : ℝ) / Nat.card (localConductorAnnihilator4 P v hP K) = _
  have he : (Nat.card ↥(localConductorAnnihilator4 P v hP H ⊓
    localConductorAnnihilator4 P v hP K) : ℝ) / Nat.card (localConductorAnnihilator4 P v hP K) =
      (Nat.card ↥(H⊓K) : ℝ)/Nat.card H := hs
  rw [he]
  change (Nat.card ↥(H⊓K) : ℝ) / Nat.card H =
    (Nat.card ↥(H⊓K) : ℝ) / Nat.card K * ((Nat.card K : ℝ)/Nat.card H)
  have hK : (Nat.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [div_mul_div_cancel₀ hK]

/-- Specialize the exact duality ratio to a genuine normalized
order-stable lattice, whose index is the already verified base-prime
power. -/
theorem localNormalizedConductorBoxDual4_relativeMass
    (M : NormalizedLocalOrderLattice4 P v hP) (k : T) :
    let H := M.carrier.map (localConductorQuotientMap4 P v hP)
    localConductorRelativeBoxMass4 P v hP (localConductorAnnihilator4 P v hP H)
      (conductorBoxReverse4 d k) =
      (q : ℝ)^normalizedLocalOrderColength4 P v hP M *
        (∏ w : W, (localConductorResidueInv4 P v w)^(k w).val) *
        localConductorRelativeBoxMass4 P v hP H k := by
  dsimp only
  let f := localConductorQuotientMap4 P v hP
  let H := M.carrier.map f
  let K := localConductorQuotientBox4 P v hP k
  have hi : H.index = M.carrier.index := AddSubgroup.index_map_eq _
    Ideal.Quotient.mk_surjective (by
      rw [localConductorQuotientMap4_ker]
      exact normalizedLocalOrderLattice4_containsExactConductor P v hP M)
  have hc := H.card_mul_index
  rw [hi,normalizedLocalOrderColength4_spec] at hc
  have hcr : (Nat.card H : ℝ) * (q : ℝ)^normalizedLocalOrderColength4 P v hP M =
      Nat.card G := by exact_mod_cast hc
  let : Finite G := localGorensteinFiniteQuotient4 P v hP
  let : Finite H := Finite.of_injective Subtype.val Subtype.val_injective
  let : Nonempty H := ⟨⟨0,H.zero_mem⟩⟩
  have hH : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hG : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hratio : (Nat.card K : ℝ) / Nat.card H =
      (q : ℝ)^normalizedLocalOrderColength4 P v hP M * ((Nat.card K : ℝ)/Nat.card G) := by
    field_simp [hH,hG]
    rw [←hcr]
    ring
  change localConductorRelativeBoxMass4 P v hP (localConductorAnnihilator4 P v hP H)
    (conductorBoxReverse4 d k) = _
  rw [localConductorBoxDual4_relativeMass,hratio,localConductorQuotientBox4_probability]
  ring

end Local
end TruthMines.Results.GL4BeyondEndoscopy
