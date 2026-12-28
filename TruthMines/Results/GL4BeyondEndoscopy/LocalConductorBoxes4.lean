-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalConductorAmbientDual4
public import TruthMines.Results.GL4BeyondEndoscopy.ConductorBoxMass4

/-! # Actual valuation boxes in the finite conductor quotient -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "Z" => (monogenicLocalProductIntegers4 P v)
local notation "q" => v.asIdeal.absNorm

attribute [local instance] Place.Above.finite
local instance localProductDVRBox4 (w : W) : IsDiscreteValuationRing w.val.subring := by
  obtain ⟨z,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ E₀) v).surjective w
  change IsDiscreteValuationRing (Local.integers (Place.fin z.val).Completion)
  infer_instance

/-- Membership in the exact ideal of a valuation tuple is the
componentwise divisibility by its actual uniformizers. -/
theorem localValuationIdeal4_mem_iff (k : W → ℕ) (x : Z) :
    x ∈ Ideal.span {localProductValuationGenerator4 P v k} ↔
      ∀ w : W, (localProductUniformizer4 P v w)^k w ∣ localProductIntegerEquiv4 P v x w := by
  let e := localProductIntegerEquiv4 P v
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,rfl⟩ w
    refine ⟨e y w,?_⟩
    rw [map_mul,Pi.mul_apply]
    rfl
  · intro hx
    choose y hy using hx
    refine ⟨e.symm y,?_⟩
    apply e.injective
    rw [map_mul,e.apply_symm_apply]
    funext w
    exact hy w

theorem localValuationIdeal4_le_iff (k t : W → ℕ) :
    Ideal.span {localProductValuationGenerator4 P v t} ≤
      Ideal.span {localProductValuationGenerator4 P v k} ↔ ∀ w : W, k w≤t w := by
  rw [Ideal.span_le,Set.singleton_subset_iff]
  change localProductValuationGenerator4 P v t ∈ (Ideal.span {localProductValuationGenerator4 P v k}) ↔ _
  rw [localValuationIdeal4_mem_iff]
  apply forall_congr'
  intro w
  change (localProductUniformizer4 P v w)^k w ∣ (localProductIntegerEquiv4 P v
    ((localProductIntegerEquiv4 P v).symm (fun o => (localProductUniformizer4 P v o)^t o)) w) ↔ _
  rw [(localProductIntegerEquiv4 P v).apply_symm_apply]
  exact pow_dvd_pow_iff (localProductUniformizer4_irreducible P v w).ne_zero
    (localProductUniformizer4_irreducible P v w).not_isUnit

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "G" => (Z ⧸ C₀)
local notation "d" => localConductorValuations4 P v hP

abbrev LocalConductorBox4 := ConductorBox4 d

local notation "T" => (LocalConductorBox4 P v hP)

def localConductorBoxGenerator4 (k : T) : Z :=
  localProductValuationGenerator4 P v (fun w => (k w).val)

def localConductorBoxIdeal4 (k : T) : Ideal Z :=
  Ideal.span {localConductorBoxGenerator4 P v hP k}

theorem localConductorBoxIdeal4_containsConductor (k : T) :
    C₀ ≤ localConductorBoxIdeal4 P v hP k := by
  rw [localConductorValuations4_spec]
  exact (localValuationIdeal4_le_iff P v _ _).mpr (fun w => Nat.le_of_lt_succ (k w).isLt)

def localConductorQuotientBox4 (k : T) : AddSubgroup G :=
  ((localConductorBoxIdeal4 P v hP k).toAddSubgroup).map (localConductorQuotientMap4 P v hP)

theorem localConductorQuotientBox4_mk_mem (k : T) (x : Z) :
    Ideal.Quotient.mk C₀ x ∈ localConductorQuotientBox4 P v hP k ↔
      x ∈ localConductorBoxIdeal4 P v hP k := by
  change x ∈ (localConductorQuotientBox4 P v hP k).comap (localConductorQuotientMap4 P v hP) ↔ _
  have hle : (C₀).toAddSubgroup ≤ (localConductorBoxIdeal4 P v hP k).toAddSubgroup :=
    localConductorBoxIdeal4_containsConductor P v hP k
  rw [localConductorQuotientBox4,AddSubgroup.comap_map_eq,localConductorQuotientMap4_ker,
    sup_of_le_left hle]
  rfl

/-- The actual additive index of a valuation box in the finite
conductor quotient. -/
theorem localConductorQuotientBox4_index (k : T) :
    (localConductorQuotientBox4 P v hP k).index =
      q^(∑ w : W, localProductInertiaDegree4 P v w*(k w).val) := by
  rw [localConductorQuotientBox4,
    AddSubgroup.index_map_eq _ Ideal.Quotient.mk_surjective (by
      rw [localConductorQuotientMap4_ker]
      exact localConductorBoxIdeal4_containsConductor P v hP k),
    localConductorBoxIdeal4,localConductorBoxGenerator4,localValuationIdeal_eq_range4]
  exact valuationGeneratorMul4_range_index P v _

/-- Actual cardinal of the complete finite conductor quotient. -/
theorem localConductorQuotient4_card :
    Nat.card G = q^(∑ w : W, localProductInertiaDegree4 P v w*d w) :=
  localConductor4_index P v hP

/-- Cardinal of each box, before averaging over the whole quotient. -/
theorem localConductorQuotientBox4_card (k : T) :
    Nat.card (localConductorQuotientBox4 P v hP k) =
      q^(∑ w : W, localProductInertiaDegree4 P v w*(d w-(k w).val)) := by
  let H := localConductorQuotientBox4 P v hP k
  have he := H.card_mul_index
  rw [localConductorQuotient4_card,localConductorQuotientBox4_index] at he
  have hq := rationalLocalAbsNorm_prime4 v
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos _)
  rw [he,← pow_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [← mul_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (k w).isLt)]

end Local
end TruthMines.Results.GL4BeyondEndoscopy
