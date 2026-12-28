-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrbitalUnitLocus4
public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderUnitAction4

/-! # The actual normalized order lattices are full vector lattices -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Module Set Filter
open scoped Classical Matrix Polynomial BigOperators Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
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

@[reducible] local instance localNormalizedOrbitalAboveAlgebra4 (w : W) :
    NormedAlgebra F w.val.Completion := Place.Above.algebra w

theorem localOrbitalOrderScalar4 (a : O) :
    (R₀ (AdjoinRoot.of (monogenicLocalIntegralPoly4 P v) a)).val =
      algebraMap F B (a:F) := by
  funext w
  exact monogenicLocalOrderEmbed4_coeff P v a w

theorem localOrbitalOrderRoot4 :
    (R₀ (AdjoinRoot.root (monogenicLocalIntegralPoly4 P v))).val = localOrbitalRoot4 P v := by
  funext w
  exact (monogenicLocalOrderEmbed4_root P v w).trans (monogenicLocalToProduct4_root P v w).symm

/-- The exact carrier of a normalized lattice inside the actual
characteristic algebra, with the scalar action inherited from its order. -/
def normalizedOrbitalLattice4 (M : NormalizedLocalOrderLattice4 P v hP) : Submodule O B where
  carrier := Subtype.val '' (M.carrier : Set Z)
  zero_mem' := ⟨0,M.carrier.zero_mem,rfl⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,M.carrier.add_mem hx hy,rfl⟩
  smul_mem' a := by
    rintro _ ⟨x,hx,rfl⟩
    let t := R₀ (AdjoinRoot.of (monogenicLocalIntegralPoly4 P v) a)
    refine ⟨t*x,M.stable t ⟨_,rfl⟩ x hx,?_⟩
    change t.val*x.val = (a:F) • x.val
    rw [show t.val=algebraMap F B (a:F) from localOrbitalOrderScalar4 P v hP a,Algebra.smul_def]

theorem normalizedOrbitalLattice4_mem (M : NormalizedLocalOrderLattice4 P v hP) (x : Z) :
    x.val ∈ normalizedOrbitalLattice4 P v hP M ↔ x ∈ M.carrier := by
  change (∃ z ∈ M.carrier,z.val=x.val) ↔ _
  exact ⟨fun ⟨z,hz,he⟩ => (Subtype.ext he : z=x) ▸ hz,fun h => ⟨x,h,rfl⟩⟩

theorem normalizedOrbitalLattice4_fg (M : NormalizedLocalOrderLattice4 P v hP) :
    (normalizedOrbitalLattice4 P v hP M).FG :=
  (localProductIntegerLattice4_fg P v).of_le (by
    rintro x ⟨y,_,rfl⟩
    exact y.property)

theorem normalizedOrbitalLattice4_full (M : NormalizedLocalOrderLattice4 P v hP) :
    Submodule.span F (normalizedOrbitalLattice4 P v hP M : Set B)=⊤ := by
  obtain ⟨a,ha0,ha,hC⟩ := monogenicLocalOrder_hasConductorScalar4 P v hP
  have hM := normalizedLocalOrderLattice4_containsConductor P v hP a ha hC M
  let S := Submodule.span F (normalizedOrbitalLattice4 P v hP M : Set B)
  have hsub : (localProductIntegerLattice4 P v : Set B) ⊆ S := by
    intro x hx
    let z : Z := ⟨x,hx⟩
    have ht : a • x ∈ S := by
      apply Submodule.subset_span
      exact ⟨scalarIntegralProduct4 P v a ha z,hM ⟨z,rfl⟩,rfl⟩
    have he := S.smul_mem a⁻¹ ht
    rwa [inv_smul_smul₀ ha0] at he
  apply top_unique
  rw [←localProductIntegerLattice4_full P v]
  exact Submodule.span_le.mpr hsub

theorem normalizedOrbitalLattice4_isLattice (M : NormalizedLocalOrderLattice4 P v hP) :
    Submodule.IsLattice F (normalizedOrbitalLattice4 P v hP M) :=
  ⟨normalizedOrbitalLattice4_fg P v hP M,normalizedOrbitalLattice4_full P v hP M⟩

theorem normalizedOrbitalLattice4_root_stable (M : NormalizedLocalOrderLattice4 P v hP)
    (x : B) (hx : x ∈ normalizedOrbitalLattice4 P v hP M) :
    localOrbitalRoot4 P v*x ∈ normalizedOrbitalLattice4 P v hP M := by
  obtain ⟨z,hz,rfl⟩ := hx
  let t := R₀ (AdjoinRoot.root (monogenicLocalIntegralPoly4 P v))
  refine ⟨t*z,M.stable t ⟨_,rfl⟩ z hz,?_⟩
  change t.val*z.val = _
  rw [localOrbitalOrderRoot4 P v hP]

variable (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
variable (hγ : γ.val.charpoly=P.map (algebraMap ℤ ℚ))
local notation "Eval" => localOrbitalEval4 P v γ hγ

theorem exists_matrix_normalizedOrbitalLattice4 (M : NormalizedLocalOrderLattice4 P v hP) :
    ∃ g : FinitePlaceGL 4 v, matrixLattice g =
      (normalizedOrbitalLattice4 P v hP M).map ((Eval).restrictScalars O).toLinearMap := by
  let N := normalizedOrbitalLattice4 P v hP M
  let J := N.map ((Eval).restrictScalars O).toLinearMap
  have hf : J.FG := (normalizedOrbitalLattice4_fg P v hP M).map _
  have hs : Submodule.span F (J : Set (Fin 4 → F))=⊤ := by
    change Submodule.span F ((Eval).toLinearMap '' (N : Set B))=⊤
    rw [←Submodule.map_span,normalizedOrbitalLattice4_full P v hP M,
      Submodule.map_top,LinearMap.range_eq_top.mpr (Eval).surjective]
  exact exists_matrixLattice4 J ⟨hf,hs⟩

end Local
end TruthMines.Results.GL4BeyondEndoscopy
