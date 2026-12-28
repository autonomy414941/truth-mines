-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.OrbitalMatrixLattices4

/-! # Normalize every actual monogenic-stable matrix lattice -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Module Set Filter
open scoped Classical Matrix Polynomial BigOperators Topology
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
local notation "R₀" => monogenicLocalOrderIntoIntegers4 P v hP

@[reducible] local instance localNormalizationAboveAlgebra4 (w : W) :
    NormedAlgebra F w.val.Completion := Place.Above.algebra w

theorem orbitalOrderStable_of_root4 (J : Submodule O B)
    (hJ : ∀ x∈J, localOrbitalRoot4 P v*x∈J) (x : B) (hx : x∈J)
    (r : AdjoinRoot (monogenicLocalIntegralPoly4 P v)) :
    (R₀ r).val*x∈J := by
  induction r using AdjoinRoot.induction_on with
  | ih p =>
    let ρ : O[X] →+* B := (monogenicLocalOrderEmbed4 P v).comp (AdjoinRoot.mk _)
    change ρ p*x∈J
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add,add_mul]
      exact J.add_mem hp hq
    | monomial n a =>
      have hroot : ρ X=localOrbitalRoot4 P v := by
        change monogenicLocalOrderEmbed4 P v (AdjoinRoot.mk _ X)=_
        rw [AdjoinRoot.mk_X]
        exact localOrbitalOrderRoot4 P v hP
      have hscalar : ρ (C a)=algebraMap F B (a:F) := by
        change monogenicLocalOrderEmbed4 P v (AdjoinRoot.mk _ (C a))=_
        rw [AdjoinRoot.mk_C]
        exact localOrbitalOrderScalar4 P v hP a
      rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hroot,hscalar,mul_assoc,←Algebra.smul_def]
      apply J.smul_mem a
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        rw [pow_succ',mul_assoc]
        exact hJ _ ih

theorem orbitalFullLatticeSupport4 (J : Submodule O B)
    (hJ : Submodule.span F (J : Set B)=⊤) (w : W) :
    ∃ x∈J, x w≠0 := by
  by_contra! h
  let f := (Pi.evalAlgHom F (fun w : W => w.val.Completion) w).toLinearMap
  have hle : Submodule.span F (J : Set B) ≤ f.ker := Submodule.span_le.mpr h
  rw [hJ] at hle
  have h1 : (1:B) ∈ f.ker := hle (by simp)
  change (1:w.val.Completion)=0 at h1
  exact one_ne_zero h1

/-- Pull the scaled full lattice into the maximal integer ring. The
result is a genuine integral order lattice with full support. -/
def orbitalScaledIntegralLattice4 (J : Submodule O B)
    (hJ : ∀ x∈J, localOrbitalRoot4 P v*x∈J)
    (hJfull : Submodule.span F (J : Set B)=⊤) (a : F) (ha : a≠0)
    (haJ : J.map (orbitalScalarMul4 P v a) ≤ localProductIntegerLattice4 P v) :
    IntegralLocalOrderLattice4 P v hP where
  carrier := (J.map (orbitalScalarMul4 P v a)).toAddSubgroup.comap (monogenicLocalProductIntegers4 P v).subtype.toAddMonoidHom
  stable r hr m hm := by
    obtain ⟨t,rfl⟩ := hr
    change (m.val : B)∈J.map (orbitalScalarMul4 P v a) at hm
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp hm
    change ((R₀ t).val*m.val)∈J.map (orbitalScalarMul4 P v a)
    refine Submodule.mem_map.mpr ⟨(R₀ t).val*x,orbitalOrderStable_of_root4 P v hP J hJ x hx t,?_⟩
    change a • ((R₀ t).val*x)=(R₀ t).val*m.val
    rw [←he,orbitalScalarMul4_apply,Algebra.mul_smul_comm]
  fullSupport w := by
    obtain ⟨x,hx,hx0⟩ := orbitalFullLatticeSupport4 P v J hJfull w
    let y := orbitalScalarMul4 P v a x
    have hy : y∈J.map (orbitalScalarMul4 P v a) := Submodule.mem_map_of_mem hx
    let z : Z := ⟨y,haJ hy⟩
    refine ⟨z,hy,?_⟩
    change algebraMap F w.val.Completion a*x w≠0
    exact mul_ne_zero (by simpa only [map_zero] using (algebraMap F w.val.Completion).injective.ne ha) hx0

theorem orbitalScaledIntegralLattice4_mem (J : Submodule O B)
    (hJ : ∀ x∈J, localOrbitalRoot4 P v*x∈J) (hJfull : Submodule.span F (J : Set B)=⊤)
    (a : F) (ha : a≠0) (haJ : J.map (orbitalScalarMul4 P v a) ≤ localProductIntegerLattice4 P v)
    (z : Z) :
    z∈(orbitalScaledIntegralLattice4 P v hP J hJ hJfull a ha haJ).carrier ↔
      z.val∈J.map (orbitalScalarMul4 P v a) := Iff.rfl

/-- Any full stable lattice is the translate of a normalized lattice by
a single actual unit of the completed characteristic algebra. -/
theorem exists_normalizedOrbitalLattice4 (J : Submodule O B) (hJfg : J.FG)
    (hJfull : Submodule.span F (J : Set B)=⊤)
    (hJ : ∀ x∈J, localOrbitalRoot4 P v*x∈J) :
    ∃ (M : NormalizedLocalOrderLattice4 P v hP) (u : Bˣ),
      ∀ x : B, x∈normalizedOrbitalLattice4 P v hP M ↔ u.val*x∈J := by
  obtain ⟨a,ha,haJ⟩ := exists_orbitalScalarIntegral4 P v J hJfg
  let I := orbitalScaledIntegralLattice4 P v hP J hJ hJfull a ha haJ
  obtain ⟨⟨M,k⟩,he⟩ := (integralLocalOrderLatticeEquiv4 P v hP).surjective I
  have hI : valuationMultiplyNormalized4 P v hP M k=I := he
  let b := localProductValuationGenerator4 P v k
  have hb : IsUnit (b.val : B) := by
    rw [Pi.isUnit_iff]
    exact fun w => isUnit_iff_ne_zero.mpr (localProductValuationGenerator4_ne_zero P v k w)
  let ub := hb.unit
  let ua : Bˣ := Units.map (algebraMap F B).toMonoidHom (Units.mk0 a ha)
  refine ⟨M,ua⁻¹*ub,fun x => ?_⟩
  have hbval : ub.val=b.val := hb.unit_spec
  have hu (y : B) : a • ((ua⁻¹*ub).val*y)=b.val*y := by
    rw [Algebra.smul_def]
    change ua.val*((ua⁻¹).val*ub.val*y)=_
    rw [←mul_assoc,←mul_assoc,Units.mul_inv,one_mul,hbval]
  have haiff (y : B) : y∈J ↔ a • y∈J.map (orbitalScalarMul4 P v a) := by
    constructor
    · exact fun hy => Submodule.mem_map_of_mem hy
    · rintro ⟨z,hz,hze⟩
      have he : a • z=a • y := hze
      have hz' : z=y := (smul_right_injective B ha) he
      exact hz' ▸ hz
  rw [haiff,hu]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hz' : valuationGeneratorMul4 P v k z∈I.carrier := by
      rw [←hI]
      exact ⟨z,hz,rfl⟩
    exact (orbitalScaledIntegralLattice4_mem P v hP J hJ hJfull a ha haJ _).mp hz'
  · intro hx
    have hxZ : b.val*x∈Z := haJ hx
    let z : Z := ⟨b.val*x,hxZ⟩
    have hz : z∈I.carrier := (orbitalScaledIntegralLattice4_mem P v hP J hJ hJfull a ha haJ z).mpr hx
    rw [←hI] at hz
    obtain ⟨m,hm,hmz⟩ := hz
    refine ⟨m,hm,?_⟩
    have he : b.val*m.val=b.val*x := congrArg Subtype.val hmz
    exact hb.mul_left_cancel he

end Local
end TruthMines.Results.GL4BeyondEndoscopy
