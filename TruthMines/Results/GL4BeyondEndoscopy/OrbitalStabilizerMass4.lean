-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.OrbitalDoubleCoset4
public import Mathlib.GroupTheory.Index

/-! # Exact Haar mass of actual normalized lattice stabilizers -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial MeasureTheory MeasureTheory.Measure Set
open scoped Classical Matrix Polynomial ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.IntegralLattice
open TruthMines.Core.MeasureTheory.CompactOpenWeil

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)
variable (hP : P.Monic)
variable (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
variable (hγ : γ.val.charpoly=P.map (algebraMap ℤ ℚ))
local notation "F" => Place.Completion (Place.fin v)
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => monogenicLocalProductIntegers4 P v
local notation "W" => Place.Above (algebraMap ℚ (monogenicRationalAlgebra4 P)) (Place.fin v)
local notation "N" => NormalizedLocalOrderLattice4 P v hP
local notation "G" => FinitePlaceGL 4 v
local notation "K" => Hyperspecial 4 v
local notation "C" => localCentralizerGL4 v γ
local notation "E" => localOrbitalCentralizerEquiv4 P v γ hγ
local notation "lat" => orbitalMatrixLattice4 P v γ hγ
local notation "nlat" => normalizedOrbitalLattice4 P v hP
local notation "η" => localCentralizerHaar4 v γ

@[reducible] local instance localOrbitalStabilizerAboveAlgebra4 (w : W) :
    NormedAlgebra F w.val.Completion := Place.Above.algebra w

def orbitalIntegerUnitHom4 : Zˣ →* C :=
  (E).toMonoidHom.comp (Units.map (monogenicLocalProductIntegers4 P v).subtype.toMonoidHom)

def orbitalIntegerUnitSubgroup4 : Subgroup C := (orbitalIntegerUnitHom4 P v γ hγ).range

local notation "U" => orbitalIntegerUnitSubgroup4 P v γ hγ

theorem orbitalIntegerUnitSubgroup4_carrier :
    (U : Set C)=integralCentralizerUnits4 v γ := by
  ext t
  let u := (E).symm t
  have hu : E u=t := (E).apply_symm_apply t
  rw [←hu,localOrbitalUnitLocus4]
  constructor
  · rintro ⟨a,ha⟩
    change E (Units.map (monogenicLocalProductIntegers4 P v).subtype.toMonoidHom a)=E u at ha
    have he := (E).injective ha
    exact ⟨(congrArg Units.val he) ▸ a.val.property,
      (congrArg Units.inv he) ▸ a.inv.property⟩
  · intro h
    exact ⟨localProductIntegerUnit4 P v u h,by
      change E (Units.map (monogenicLocalProductIntegers4 P v).subtype.toMonoidHom
        (localProductIntegerUnit4 P v u h))=E u
      rw [localProductIntegerUnit4_map]⟩

/-- The actual subgroup fixing a hyperspecial right coset. -/
def orbitalLatticeStabilizer4 (g : G) : Subgroup C :=
  (K).comap ((MulAut.conj g⁻¹).toMonoidHom.comp (C).subtype)

theorem orbitalLatticeStabilizer4_carrier (g : G) :
    (orbitalLatticeStabilizer4 v γ g : Set C)=compactStabilizer C K g := by
  ext c
  change g⁻¹*c.val*(g⁻¹)⁻¹∈K ↔ g⁻¹*c.val*g∈K
  rw [inv_inv]

theorem orbitalLatticeStabilizer4_iff (g : G) (c : C) :
    c∈orbitalLatticeStabilizer4 v γ g ↔ lat g=lat (c.val*g) := by
  change c∈(orbitalLatticeStabilizer4 v γ g : Set C) ↔ _
  rw [orbitalLatticeStabilizer4_carrier]
  change g⁻¹*c.val*g∈K ↔ _
  rw [orbitalMatrixLattice4_eq_iff,mul_assoc]

/-- Normalization implies that every stabilizing centralizer unit and
its inverse are integral in every component. -/
theorem orbitalLatticeStabilizer4_le (M : N) :
    orbitalLatticeStabilizer4 v γ (normalizedOrbitalMatrix4 P v hP γ hγ M) ≤ U := by
  let g := normalizedOrbitalMatrix4 P v hP γ hγ M
  intro c hc
  let u := (E).symm c
  have hu : E u=c := (E).apply_symm_apply c
  have he := (orbitalLatticeStabilizer4_iff P v γ hγ g c).mp hc
  have ht : ∀ x : B, x∈nlat M ↔ u.val*x∈nlat M := by
    intro x
    have h := orbitalMatrixLattice4_centralizer P v γ hγ g u x
    rw [hu,←he,normalizedOrbitalMatrix4_lattice] at h
    exact h.symm
  change c∈(U : Set C)
  rw [orbitalIntegerUnitSubgroup4_carrier,←hu,localOrbitalUnitLocus4]
  exact normalizedOrbital_mem_integerUnit4 P v hP M M u ht

theorem orbitalLatticeStabilizer4_comap (M : N) :
    (orbitalLatticeStabilizer4 v γ (normalizedOrbitalMatrix4 P v hP γ hγ M)).comap
      (orbitalIntegerUnitHom4 P v γ hγ) = MulAction.stabilizer Zˣ M := by
  let g := normalizedOrbitalMatrix4 P v hP γ hγ M
  ext u
  change orbitalIntegerUnitHom4 P v γ hγ u∈orbitalLatticeStabilizer4 v γ g ↔ u • M=M
  rw [orbitalLatticeStabilizer4_iff P v γ hγ,normalizedOrbitalMatrix4_lattice]
  have he : lat ((orbitalIntegerUnitHom4 P v γ hγ u).val*g)=nlat (u • M) := by
    ext y
    let ub := Units.map (monogenicLocalProductIntegers4 P v).subtype.toMonoidHom u
    have h := orbitalMatrixLattice4_centralizer P v γ hγ g ub (ub.inv*y)
    rw [←mul_assoc,Units.val_inv,one_mul,normalizedOrbitalMatrix4_lattice] at h
    have h' := normalizedOrbitalLattice4_smul_mem P v hP u M (ub.inv*y)
    change ub.val*(ub.inv*y)∈_ ↔ _ at h'
    rw [←mul_assoc,Units.val_inv,one_mul] at h'
    exact h.trans h'.symm
  rw [he,(normalizedOrbitalLattice4_injective P v hP).eq_iff,eq_comm]

/-- Exact reciprocal stabilizer mass in the frozen Haar normalization:
the weight is the cardinality of the actual integral-unit orbit. -/
theorem orbitalStabilizerMass4 (M : N) :
    (η (compactStabilizer C K (normalizedOrbitalMatrix4 P v hP γ hγ M)))⁻¹ =
      ((MulAction.orbit Zˣ M).ncard : ℝ≥0∞) := by
  let g := normalizedOrbitalMatrix4 P v hP γ hγ M
  let S := orbitalLatticeStabilizer4 v γ g
  let J := S.subgroupOf U
  let : BorelSpace C := Subtype.borelSpace _
  let : BorelSpace U := Subtype.borelSpace _
  let : IsHaarMeasure η := localCentralizerHaar4_isHaar v γ
  have hreg : IsRegularEllipticGL4Q γ := localOrbitalIrreducible4 P γ hγ
  have hUo : IsOpen (U : Set C) := by
    rw [orbitalIntegerUnitSubgroup4_carrier]
    exact integralCentralizerUnits4_isOpen v γ
  have hU : η (U : Set C)=1 := by
    rw [orbitalIntegerUnitSubgroup4_carrier]
    exact localCentralizerHaar4_unitMass v γ hreg
  have hSJ : S≤U := orbitalLatticeStabilizer4_le P v hP γ hγ M
  have hSo : IsOpen (S : Set C) := by
    rw [orbitalLatticeStabilizer4_carrier]
    exact isOpen_compactStabilizer g (finitePlaceIntegralSubgroup_isOpen 4 v)
  have hJ : MeasurableSet (J : Set U) :=
    (hSo.preimage continuous_subtype_val).measurableSet
  have hi : J.index=(MulAction.orbit Zˣ M).ncard := by
    change S.relIndex (orbitalIntegerUnitHom4 P v γ hγ).range = _
    rw [←Subgroup.index_comap (H := S) (orbitalIntegerUnitHom4 P v γ hγ),
      orbitalLatticeStabilizer4_comap,MulAction.index_stabilizer]
  let : Finite N := normalizedLocalOrderLattice4_finite P v hP
  have hn : (MulAction.orbit Zˣ M).ncard≠0 :=
    ((Set.ncard_pos (Set.toFinite (MulAction.orbit Zˣ M))).mpr ⟨M,MulAction.mem_orbit_self M⟩).ne'
  let : J.FiniteIndex := ⟨hi.symm ▸ hn⟩
  let ν : Measure U := Measure.comap Subtype.val η
  let : IsMulLeftInvariant ν := IsMulLeftInvariant.comap η (f := (U).subtype)
    (MeasurableEmbedding.subtype_coe hUo.measurableSet)
  have hν : ν Set.univ=1 := by
    calc
      ν Set.univ = η (Subtype.val '' (Set.univ : Set U)) :=
        (MeasurableEmbedding.subtype_coe hUo.measurableSet).comap_apply η _
      _ = 1 := by rw [Set.image_univ,Subtype.range_coe,hU]
  have hνJ : ν (J : Set U)=η (S : Set C) := by
    calc
      ν (J : Set U)=η (Subtype.val '' (J : Set U)) :=
        (MeasurableEmbedding.subtype_coe hUo.measurableSet).comap_apply η _
      _ = η (S : Set C) := by
        congr 1
        ext c
        constructor
        · rintro ⟨x,hx,he⟩
          have hh : x.val∈S := hx
          exact he ▸ hh
        · intro hc
          exact ⟨⟨c,hSJ hc⟩,hc,rfl⟩
  have hm := J.index_mul_measure hJ ν
  rw [hνJ,hν,hi] at hm
  have hz : η (S : Set C)≠0 := by
    intro h
    rw [h,mul_zero] at hm
    exact zero_ne_one hm
  have ht : η (S : Set C)≠∞ :=
    ne_of_lt ((measure_mono hSJ).trans_lt (by rw [hU]; exact ENNReal.one_lt_top))
  have he := congrArg (fun z : ℝ≥0∞ => z*(η (S : Set C))⁻¹) hm
  rw [mul_assoc,ENNReal.mul_inv_cancel hz ht,mul_one,one_mul] at he
  rw [←orbitalLatticeStabilizer4_carrier]
  exact he.symm

end Local
end TruthMines.Results.GL4BeyondEndoscopy
