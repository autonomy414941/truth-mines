-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.OrbitalLatticeNormalization4
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Actual maximal-order unit orbits of normalized monogenic lattices -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Module Set
open scoped Classical Matrix Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.IntegralLattice

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)
variable (hP : P.Monic)
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => monogenicLocalProductIntegers4 P v
local notation "W" => Place.Above (algebraMap ℚ (monogenicRationalAlgebra4 P)) (Place.fin v)
local notation "N" => NormalizedLocalOrderLattice4 P v hP

@[reducible] local instance localNormalizedOrbitAboveAlgebra4 (w : W) :
    NormedAlgebra F w.val.Completion := Place.Above.algebra w

/-- The native unit action on the full normalized finite family. -/
instance normalizedOrbitalMulAction4 : MulAction Zˣ N where
  smul := localNormalizedUnitAction4 P v hP
  one_smul M := by
    apply NormalizedLocalOrderLattice4.ext
    change M.carrier.map (localOrderUnitMul4 P v 1).toLinearMap.toAddMonoidHom = _
    have he : (localOrderUnitMul4 P v 1).toLinearMap.toAddMonoidHom = AddMonoidHom.id Z := by
      apply AddMonoidHom.ext
      intro x
      change (1:Z)*x=x
      exact one_mul x
    rw [he,AddSubgroup.map_id]
  mul_smul u w M := by
    apply NormalizedLocalOrderLattice4.ext
    change M.carrier.map (localOrderUnitMul4 P v (u*w)).toLinearMap.toAddMonoidHom =
      (M.carrier.map (localOrderUnitMul4 P v w).toLinearMap.toAddMonoidHom).map
        (localOrderUnitMul4 P v u).toLinearMap.toAddMonoidHom
    rw [AddSubgroup.map_map]
    congr 1
    apply AddMonoidHom.ext
    intro x
    change (u.val*w.val)*x=u.val*(w.val*x)
    exact mul_assoc _ _ _

/-- Multiplication by a genuine integral unit on the normalized family
is exactly multiplication on its ambient linear lattice. -/
theorem normalizedOrbitalLattice4_smul_mem (u : Zˣ) (M : N) (x : B) :
    u.val.val*x∈normalizedOrbitalLattice4 P v hP (u • M) ↔
      x∈normalizedOrbitalLattice4 P v hP M := by
  constructor
  · rintro ⟨z,hz,hze⟩
    obtain ⟨y,hy,rfl⟩ := hz
    refine ⟨y,hy,?_⟩
    change u.val.val*y.val=u.val.val*x at hze
    have hu : IsUnit (u.val.val : B) := (Units.isUnit u).map (monogenicLocalProductIntegers4 P v).subtype
    exact hu.mul_left_cancel hze
  · rintro ⟨y,hy,rfl⟩
    exact ⟨u.val*y,⟨y,hy,rfl⟩,rfl⟩

theorem normalizedOrbitalLattice4_injective : Function.Injective (normalizedOrbitalLattice4 P v hP) := by
  intro M J h
  apply NormalizedLocalOrderLattice4.ext
  ext x
  rw [←normalizedOrbitalLattice4_mem,←normalizedOrbitalLattice4_mem,h]

/-- Normalization eliminates all nonunit factors. A multiplier between
two normalized lattices must be integral, by the actual saturation ideal. -/
theorem normalizedOrbital_mul_mem_integer4 (M : N) (u : B)
    (h : ∀ x∈normalizedOrbitalLattice4 P v hP M, u*x∈Z) : u∈Z := by
  let I : Ideal Z :=
    { carrier := {z | u*z.val∈Z}
      zero_mem' := by
        change u*(0:B)∈Z
        rw [mul_zero]
        exact (monogenicLocalProductIntegers4 P v).zero_mem
      add_mem' := by
        intro x y hx hy
        change u*(x.val+y.val)∈Z
        rw [mul_add]
        exact (monogenicLocalProductIntegers4 P v).add_mem hx hy
      smul_mem' := by
        intro c x hx
        change u*(c.val*x.val)∈Z
        rw [mul_left_comm]
        exact (monogenicLocalProductIntegers4 P v).mul_mem c.property hx }
  have hI : Ideal.span (M.carrier : Set Z) ≤ I := by
    apply Ideal.span_le.mpr
    intro z hz
    exact h _ ((normalizedOrbitalLattice4_mem P v hP M z).mpr hz)
  rw [M.saturated] at hI
  have h1 : (1:Z)∈I := hI (by simp)
  change u*1∈Z at h1
  rwa [mul_one] at h1

theorem normalizedOrbital_mem_integerUnit4 (M J : N) (u : Bˣ)
    (h : ∀ x : B, x∈normalizedOrbitalLattice4 P v hP M ↔
      u.val*x∈normalizedOrbitalLattice4 P v hP J) :
    u.val∈Z ∧ u.inv∈Z := by
  refine ⟨normalizedOrbital_mul_mem_integer4 P v hP M u.val ?_,
    normalizedOrbital_mul_mem_integer4 P v hP J u.inv ?_⟩
  · intro x hx
    obtain ⟨z,_,he⟩ := (h x).mp hx
    exact he ▸ z.property
  · intro x hx
    have h' : u.inv*x∈normalizedOrbitalLattice4 P v hP M := by
      apply (h _).mpr
      rwa [←mul_assoc,Units.val_inv,one_mul]
    obtain ⟨z,_,he⟩ := h'
    exact he ▸ z.property

/-- An integral field-product unit and its inverse lift uniquely to the
unit group of the actual product of valuation rings. -/
def localProductIntegerUnit4 (u : Bˣ) (hu : u.val∈Z ∧ u.inv∈Z) : Zˣ where
  val := ⟨u.val,hu.1⟩
  inv := ⟨u.inv,hu.2⟩
  val_inv := Subtype.ext u.val_inv
  inv_val := Subtype.ext u.inv_val

theorem localProductIntegerUnit4_map (u : Bˣ) (hu : u.val∈Z ∧ u.inv∈Z) :
    Units.map (monogenicLocalProductIntegers4 P v).subtype.toMonoidHom
      (localProductIntegerUnit4 P v u hu)=u := Units.ext rfl

theorem normalizedOrbital_unitOrbit_iff4 (M J : N) (u : Bˣ)
    (h : ∀ x : B, x∈normalizedOrbitalLattice4 P v hP M ↔
      u.val*x∈normalizedOrbitalLattice4 P v hP J) :
    ∃ a : Zˣ, a • M=J := by
  let a := localProductIntegerUnit4 P v u (normalizedOrbital_mem_integerUnit4 P v hP M J u h)
  refine ⟨a,normalizedOrbitalLattice4_injective P v hP ?_⟩
  ext y
  have he := normalizedOrbitalLattice4_smul_mem P v hP a M (u.inv*y)
  change u.val*(u.inv*y)∈_ ↔ _ at he
  rw [←mul_assoc,Units.val_inv,one_mul] at he
  rw [he,h,←mul_assoc,Units.val_inv,one_mul]

end Local
end TruthMines.Results.GL4BeyondEndoscopy
