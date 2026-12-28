-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderGorenstein4
public import TruthMines.Core.NumberTheory.Arith.Thesis.Local
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Perfect finite duality of the actual conductor quotient

The standard local character at a rational prime has kernel precisely
its integer ring. Applying it to the Gorenstein coefficient pairing
gives a perfect finite pairing on the actual integer-product conductor
quotient. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

theorem rationalPlacePsi4_eq_one (v : FinPlace ℚ) (x : v.place.Completion) :
    v.place.psi x = 1 ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun hx => ?_,Place.psi_fin_eq_one v x⟩
  obtain ⟨y,hy⟩ := Thesis.exists_representative v x
  change Thesis.psiFin v x = 1 at hx
  rw [Thesis.psiFin_eq v x hy, Algebra.trace_self_apply, Thesis.phase_eq_one] at hx
  obtain ⟨m,hm⟩ := hx
  have hye : y = ((-m : ℤ) : ℚ) := by
    exact_mod_cast (neg_eq_iff_eq_neg.mp hm)
  have hsub := hy v
  rw [Pi.single_eq_same] at hsub
  have hyint : ‖algebraMap ℚ v.place.Completion y‖ ≤ 1 := by
    rw [hye,map_intCast]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  have he : x = algebraMap ℚ v.place.Completion y -
      (algebraMap ℚ v.place.Completion y-x) := by abel
  rw [he]
  rw [sub_eq_add_neg]
  have hneg : ‖-(algebraMap ℚ v.place.Completion y-x)‖ ≤ 1 := by
    rw [norm_neg]
    exact hsub
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hyint hneg)

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => (monogenicLocalProductIntegers4 P v)

@[reducible] local instance localAboveNormedAlgebraGorFinite4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

@[reducible] local instance localProductAlgebraGorFinite4 : Algebra F B :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "G" => (Z ⧸ C₀)
local notation "L" => localGorensteinPair4 P v hP

theorem localGorensteinFiniteQuotient4 : Finite G := by
  obtain ⟨a,ha,ha',hc⟩ := monogenicLocalOrder_hasConductorScalar4 P v hP
  let H := (scalarIntegralProduct4 P v a ha').range
  have hsub : H ≤ (C₀).toAddSubgroup :=
    scalarRange_le_localGorensteinConductor4 P v hP a ha' hc
  let : Finite (Z ⧸ H) := scalarIntegralProduct4_finiteQuotient P v a ha ha'
  change Finite (Z ⧸ (C₀).toAddSubgroup)
  exact Finite.of_surjective (QuotientAddGroup.map H (C₀).toAddSubgroup (AddMonoidHom.id Z) hsub)
    (QuotientAddGroup.map_surjective_of_surjective H (C₀).toAddSubgroup (AddMonoidHom.id Z)
      QuotientAddGroup.mk_surjective hsub)

/-- The character of a pairing does not depend on a conductor
representative in the first variable. -/
private theorem localGorensteinPsi4_invariant_left (x x' y : Z)
    (hx : x-x' ∈ C₀) :
    v.place.psi (L x.val y.val) = v.place.psi (L x'.val y.val) := by
  rw [← div_eq_one_iff_eq (Place.psi_ne_zero _ _),← AddChar.map_sub_eq_div,
    ← LinearMap.BilinForm.sub_left]
  apply (rationalPlacePsi4_eq_one v _).mpr
  exact hx y

private theorem localGorensteinPsi4_invariant_right (x y y' : Z)
    (hy : y-y' ∈ C₀) :
    v.place.psi (L x.val y.val) = v.place.psi (L x.val y'.val) := by
  rw [localGorensteinPair4_comm P v hP x.val y.val,
    localGorensteinPair4_comm P v hP x.val y'.val]
  exact localGorensteinPsi4_invariant_left P v hP y y' x hy

def localConductorRep4 (x : G) : Z :=
  (Ideal.Quotient.mk_surjective x).choose

private theorem localConductorRep4_spec (x : G) :
    Ideal.Quotient.mk C₀ (localConductorRep4 P v hP x) = x :=
  (Ideal.Quotient.mk_surjective x).choose_spec

/-- Genuine perfect pairing on the finite quotient, evaluated using a
representative only after proving independence of that representative. -/
def localConductorPair4 (x y : G) : ℂ :=
  v.place.psi (L (localConductorRep4 P v hP x).val (localConductorRep4 P v hP y).val)

@[simp] theorem localConductorPair4_mk (x y : Z) :
    localConductorPair4 P v hP (Ideal.Quotient.mk C₀ x) (Ideal.Quotient.mk C₀ y) =
      v.place.psi (L x.val y.val) := by
  let x' := localConductorRep4 P v hP (Ideal.Quotient.mk C₀ x)
  let y' := localConductorRep4 P v hP (Ideal.Quotient.mk C₀ y)
  have hx : x'-x ∈ C₀ := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    (localConductorRep4_spec P v hP _)
  have hy : y'-y ∈ C₀ := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    (localConductorRep4_spec P v hP _)
  change v.place.psi (L x'.val y'.val) = _
  rw [localGorensteinPsi4_invariant_left P v hP x' x y' hx,
    localGorensteinPsi4_invariant_right P v hP x y' y hy]

theorem localConductorPair4_comm (x y : G) :
    localConductorPair4 P v hP x y = localConductorPair4 P v hP y x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [localConductorPair4_mk,localGorensteinPair4_comm P v hP a.val b.val]

/-- Each quotient element gives an actual additive character. -/
def localConductorCharacter4 (x : G) : AddChar G ℂ where
  toFun := localConductorPair4 P v hP x
  map_zero_eq_one' := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_zero (Ideal.Quotient.mk C₀),localConductorPair4_mk]
    change v.place.psi (L a.val 0) = 1
    rw [LinearMap.BilinForm.zero_right,AddChar.map_zero_eq_one]
  map_add_eq_mul' y z := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective z
    change localConductorPair4 P v hP (Ideal.Quotient.mk C₀ a)
      (Ideal.Quotient.mk C₀ (b+c)) = _
    rw [localConductorPair4_mk,localConductorPair4_mk,localConductorPair4_mk]
    change v.place.psi (L a.val (b.val+c.val)) =
      v.place.psi (L a.val b.val) * v.place.psi (L a.val c.val)
    rw [LinearMap.BilinForm.add_right,AddChar.map_add_eq_mul]

theorem localConductorCharacter4_eq_one_iff (x : G) :
    localConductorCharacter4 P v hP x = 1 ↔ x = 0 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  constructor
  · intro h
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    change ∀ y : Z, L a.val y.val ∈ O
    intro y
    have he := DFunLike.congr_fun h (Ideal.Quotient.mk C₀ y)
    change localConductorPair4 P v hP (Ideal.Quotient.mk C₀ a)
      (Ideal.Quotient.mk C₀ y) = 1 at he
    rw [localConductorPair4_mk] at he
    exact (rationalPlacePsi4_eq_one v _).mp he
  · intro h
    have ha := (Ideal.Quotient.eq_zero_iff_mem).mp h
    ext y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    change localConductorPair4 P v hP (Ideal.Quotient.mk C₀ a)
      (Ideal.Quotient.mk C₀ b) = 1
    rw [localConductorPair4_mk]
    exact (rationalPlacePsi4_eq_one v _).mpr (ha b)

end Local

end TruthMines.Results.GL4BeyondEndoscopy
