-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalConductorBoxes4
public import Mathlib.Algebra.Group.Pi.Units

/-! # Actual unit orbits in the conductor quotient

Each quotient element has an exact truncated valuation tuple: each
component is either a unit times the appropriate uniformizer power, or
zero in its conductor quotient. The product units give precisely the
resulting shell, and the shells partition the actual finite ring. -/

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

attribute [local instance] Place.Above.finite
local instance localProductDVRShell4 (w : W) : IsDiscreteValuationRing w.val.subring := by
  obtain ⟨z,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ E₀) v).surjective w
  change IsDiscreteValuationRing (Local.integers (Place.fin z.val).Completion)
  infer_instance

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "G" => (Z ⧸ C₀)
local notation "d" => localConductorValuations4 P v hP
local notation "T" => (LocalConductorBox4 P v hP)

/-- The genuine image of the product unit group, not an artificial
independent group attached to a valuation. -/
def localConductorUnitGroup4 : Subgroup Gˣ :=
  (Units.map (Ideal.Quotient.mk C₀).toMonoidHom).range

local notation "U" => (localConductorUnitGroup4 P v hP)

def localConductorShell4 (t : T) : Set G :=
  {x | ∃ u : U, (u.val : G) * Ideal.Quotient.mk C₀ (localConductorBoxGenerator4 P v hP t) = x}

theorem localConductorShell4_nonempty (t : T) : (localConductorShell4 P v hP t).Nonempty :=
  ⟨Ideal.Quotient.mk C₀ (localConductorBoxGenerator4 P v hP t), (1 : U), by simp⟩

/-- Valuation-box containment detects the componentwise order of
actual unit shells. -/
theorem localConductorShell4_mem_box (k t : T) {x : G}
    (hx : x ∈ localConductorShell4 P v hP t) :
    x ∈ localConductorQuotientBox4 P v hP k ↔ k≤t := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨a,ha⟩ := u.property
  have hu : (u.val : G) = Ideal.Quotient.mk C₀ a.val :=
    (congrArg Units.val ha).symm
  rw [hu,← map_mul,localConductorQuotientBox4_mk_mem]
  let I := localConductorBoxIdeal4 P v hP k
  let z := localConductorBoxGenerator4 P v hP t
  have he : a.val*z ∈ I ↔ z ∈ I := by
    constructor
    · intro h
      have h' := I.mul_mem_left (↑a⁻¹) h
      simpa only [← mul_assoc,Units.inv_mul,one_mul] using h'
    · exact I.mul_mem_left _
  rw [he]
  change z ∈ Ideal.span {localConductorBoxGenerator4 P v hP k} ↔ _
  calc
    z ∈ Ideal.span {localConductorBoxGenerator4 P v hP k} ↔
        ({z} : Set Z) ⊆ (Ideal.span {localConductorBoxGenerator4 P v hP k}) :=
      Set.singleton_subset_iff.symm
    _ ↔ Ideal.span {z} ≤ Ideal.span {localConductorBoxGenerator4 P v hP k} := Ideal.span_le.symm
    _ ↔ k≤t := localValuationIdeal4_le_iff P v _ _

/-- Actual unit shells are pairwise disjoint. -/
theorem localConductorShell4_unique (k t : T) {x : G}
    (hk : x ∈ localConductorShell4 P v hP k)
    (ht : x ∈ localConductorShell4 P v hP t) : k=t := by
  exact le_antisymm ((localConductorShell4_mem_box P v hP k t ht).mp
    ((localConductorShell4_mem_box P v hP k k hk).mpr le_rfl))
      ((localConductorShell4_mem_box P v hP t k hk).mp
        ((localConductorShell4_mem_box P v hP t t ht).mpr le_rfl))

private theorem localConductorComponentRep4 (w : W) (x : w.val.subring) :
    ∃ (k : Fin (d w+1)) (u : w.val.subringˣ),
      (localProductUniformizer4 P v w)^d w ∣
        x-(u : w.val.subring)*(localProductUniformizer4 P v w)^k.val := by
  let π := localProductUniformizer4 P v w
  let hπ := localProductUniformizer4_irreducible P v w
  by_cases hx : x=0
  · refine ⟨⟨d w,Nat.lt_succ_self _⟩,1,?_⟩
    simp [hx]
  · obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hπ
    obtain ⟨u,hu⟩ := hn.symm
    by_cases h : n≤d w
    · refine ⟨⟨n,Nat.lt_succ_of_le h⟩,u,?_⟩
      change π^d w ∣ x-u.val*π^n
      rw [mul_comm u.val,hu,sub_self]
      exact dvd_zero _
    · refine ⟨⟨d w,Nat.lt_succ_self _⟩,1,?_⟩
      have hdiv : π^d w ∣ x := by
        rw [← hu]
        exact dvd_mul_of_dvd_left (pow_dvd_pow π (by omega)) _
      simpa only [Units.val_one,one_mul] using dvd_sub hdiv (dvd_refl (π^d w))

/-- Every element of the actual conductor quotient belongs to one
unit shell. The unit is constructed in the actual product integer
ring before passage to the quotient. -/
theorem localConductorShell4_exists (x : G) :
    ∃ t : T, x ∈ localConductorShell4 P v hP t := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  let e := localProductIntegerEquiv4 P v
  choose k u hu using fun w : W => localConductorComponentRep4 P v hP w (e a w)
  let y : Zˣ := Units.map e.symm.toMonoidHom (MulEquiv.piUnits.symm u)
  let t : T := k
  let z := localConductorBoxGenerator4 P v hP t
  have he : a-y.val*z ∈ C₀ := by
    rw [localConductorValuations4_spec,localValuationIdeal4_mem_iff]
    intro w
    rw [map_sub,map_mul,Pi.sub_apply,Pi.mul_apply]
    have hY : e y.val w = (u w).val := by
      change e (e.symm ((MulEquiv.piUnits.symm u).val)) w = _
      rw [e.apply_symm_apply]
      rfl
    rw [hY]
    change (localProductUniformizer4 P v w)^d w ∣ e a w-
      (u w).val*(localProductUniformizer4 P v w)^(k w).val
    exact hu w
  let u' : U := ⟨Units.map (Ideal.Quotient.mk C₀).toMonoidHom y,⟨y,rfl⟩⟩
  refine ⟨t,u',?_⟩
  change Ideal.Quotient.mk C₀ y.val * Ideal.Quotient.mk C₀ z = Ideal.Quotient.mk C₀ a
  rw [← map_mul]
  exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr he).symm

end Local
end TruthMines.Results.GL4BeyondEndoscopy
