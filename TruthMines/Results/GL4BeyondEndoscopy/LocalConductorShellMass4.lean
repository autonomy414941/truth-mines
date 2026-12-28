-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalConductorShells4

/-! # Exact probabilities of the actual finite unit shells -/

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

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "G" => (Z ⧸ C₀)
local notation "d" => localConductorValuations4 P v hP
local notation "T" => (LocalConductorBox4 P v hP)

/-- The unique actual truncated conductor valuation of a quotient
element. Existence and uniqueness are the shell partition. -/
def localConductorValuation4 (x : G) : T :=
  Classical.choose (localConductorShell4_exists P v hP x)

theorem localConductorValuation4_spec (x : G) :
    x ∈ localConductorShell4 P v hP (localConductorValuation4 P v hP x) :=
  Classical.choose_spec (localConductorShell4_exists P v hP x)

theorem localConductorValuation4_iff (x : G) (t : T) :
    localConductorValuation4 P v hP x=t ↔ x∈localConductorShell4 P v hP t := by
  refine ⟨fun h => h ▸ localConductorValuation4_spec P v hP x,fun h => ?_⟩
  exact localConductorShell4_unique P v hP _ _ (localConductorValuation4_spec P v hP x) h

/-- Partition an actual intersection by its actual unit shells. This
holds for an arbitrary subgroup of the finite conductor quotient. -/
theorem localConductorBoxPartition4 (H : AddSubgroup G) (k : T) :
    Nat.card ↥(H ⊓ localConductorQuotientBox4 P v hP k) =
      ∑ t : T, if k≤t then Nat.card {x : G // x∈H ∧ x∈localConductorShell4 P v hP t} else 0 := by
  let J := H ⊓ localConductorQuotientBox4 P v hP k
  let f : J → T := fun x => localConductorValuation4 P v hP x.val
  let : Finite G := localGorensteinFiniteQuotient4 P v hP
  let : Finite J := Finite.of_injective Subtype.val Subtype.val_injective
  change Nat.card J = _
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm,Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : k≤t
  · rw [ite_eq_left ht]
    let e : {x : J // f x=t} ≃ {x : G // x∈H ∧ x∈localConductorShell4 P v hP t} :=
      { toFun := fun x => ⟨x.val.val,x.val.property.1,
          (localConductorValuation4_iff P v hP _ _).mp x.property⟩
        invFun := fun x => ⟨⟨x.val,x.property.1,
          (localConductorShell4_mem_box P v hP k t x.property.2).mpr ht⟩,
          (localConductorValuation4_iff P v hP _ _).mpr x.property.2⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun x => Subtype.ext rfl }
    exact Nat.card_congr e
  · rw [ite_eq_right ht]
    have : IsEmpty {x : J // f x=t} := ⟨fun x => ht
      ((localConductorShell4_mem_box P v hP k t
        ((localConductorValuation4_iff P v hP _ _).mp x.property)).mp x.val.property.2)⟩
    exact Nat.card_of_isEmpty

theorem localConductorFullBoxPartition4 (k : T) :
    Nat.card (localConductorQuotientBox4 P v hP k) =
      ∑ t : T, if k≤t then Nat.card (localConductorShell4 P v hP t) else 0 := by
  have h := localConductorBoxPartition4 P v hP (⊤ : AddSubgroup G) k
  rw [top_inf_eq] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs
  · exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
      show x ∈ (⊤ : AddSubgroup G) ∧ x ∈ localConductorShell4 P v hP t ↔
        x ∈ localConductorShell4 P v hP t from by simp))
  · rfl

/-- The reciprocal of the actual component residue cardinal. -/
def localConductorResidueInv4 (w : W) : ℝ :=
  ((q : ℝ)^localProductInertiaDegree4 P v w)⁻¹

theorem localConductorQuotientBox4_probability (k : T) :
    (Nat.card (localConductorQuotientBox4 P v hP k) : ℝ) / Nat.card G =
      ∏ w : W, (localConductorResidueInv4 P v w)^(k w).val := by
  rw [localConductorQuotientBox4_card,localConductorQuotient4_card]
  push_cast
  have he : (∑ w : W, localProductInertiaDegree4 P v w*d w) =
      (∑ w : W, localProductInertiaDegree4 P v w*(d w-(k w).val)) +
        ∑ w : W, localProductInertiaDegree4 P v w*(k w).val := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    rw [←mul_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (k w).isLt)]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (rationalLocalAbsNorm_prime4 v).ne_zero
  rw [he,pow_add,div_mul_eq_div_div,div_self (pow_ne_zero _ hq),one_div]
  simp_rw [localConductorResidueInv4,inv_pow,←pow_mul]
  rw [Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum]

private theorem localConductorShell4_upper_probability (k : T) :
    (∑ t : T, if k≤t then
      ((Nat.card (localConductorShell4 P v hP t) : ℝ) / Nat.card G) else 0) =
      ∏ w : W, (localConductorResidueInv4 P v w)^(k w).val := by
  rw [← localConductorQuotientBox4_probability P v hP k,localConductorFullBoxPartition4]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun t _ => by split_ifs <;> simp)

/-- The precise finite probability of each unit shell; uniqueness of
upper-box masses identifies it with the geometric product distribution. -/
theorem localConductorShell4_probability (t : T) :
    (Nat.card (localConductorShell4 P v hP t) : ℝ) / Nat.card G =
      ∏ w : W, conductorShellWeight4 (localConductorResidueInv4 P v w) (t w) := by
  let a : T → ℝ := fun t => (Nat.card (localConductorShell4 P v hP t) : ℝ) / Nat.card G
  let b : T → ℝ := fun t => ∏ w : W, conductorShellWeight4 (localConductorResidueInv4 P v w) (t w)
  have hh (k : T) :
      (∑ t : T, if k≤t then a t else 0) = ∑ t : T, if k≤t then b t else 0 :=
    (localConductorShell4_upper_probability P v hP k).trans
      (conductorUpperBoxMass4 d (localConductorResidueInv4 P v) k).symm
  have he : a=b := conductorUpperBoxSum4_injective d (by funext k; exact hh k)
  exact congrFun he t

end Local
end TruthMines.Results.GL4BeyondEndoscopy
