-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.NormalizedOrbitalLattice4

/-! # True matrix cosets and multiplication-stable local lattices -/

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
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => monogenicLocalProductIntegers4 P v
local notation "W" => Place.Above (algebraMap ℚ (monogenicRationalAlgebra4 P)) (Place.fin v)

@[reducible] local instance localOrbitalMatrixAboveAlgebra4 (w : W) :
    NormedAlgebra F w.val.Completion := Place.Above.algebra w

/-- The actual scalar extension multiplies by a scalar, preserving
integral linearity. -/
def orbitalScalarMul4 (a : F) : B →ₗ[O] B :=
  (a • LinearMap.id : B →ₗ[F] B).restrictScalars O

theorem orbitalScalarMul4_apply (a : F) (x : B) : orbitalScalarMul4 P v a x = a • x := rfl

/-- Every finitely generated lattice has a single nonzero scalar
denominator into the true maximal integer lattice. -/
theorem exists_orbitalScalarIntegral4 (N : Submodule O B) (hN : N.FG) :
    ∃ a : F, a≠0 ∧ N.map (orbitalScalarMul4 P v a) ≤ localProductIntegerLattice4 P v := by
  obtain ⟨s,hs⟩ := hN
  obtain ⟨u,hu,hun⟩ := NormedField.exists_norm_lt_one F
  have ht (x : B) : Tendsto (fun k : ℕ => u^k • x) atTop (𝓝 (0:B)) := by
    apply tendsto_pi_nhds.mpr
    intro w
    change Tendsto (fun k : ℕ => u^k • x w) atTop (𝓝 (0:w.val.Completion))
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hun).smul_const (x w)
  have hn : (Z : Set B) ∈ 𝓝 (0:B) :=
    (monogenicLocalProductIntegers4_isOpen P v).mem_nhds (monogenicLocalProductIntegers4 P v).zero_mem
  have he : ∀ᶠ k : ℕ in atTop, ∀ x ∈ s, u^k • x ∈ Z :=
    by
      classical
      clear hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        filter_upwards [(ht x).eventually_mem hn,ih] with k hk hks y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hk
        · exact hks y hy
  obtain ⟨k,hk⟩ := he.exists
  refine ⟨u^k,pow_ne_zero _ (norm_pos_iff.mp hu),?_⟩
  rw [←hs,Submodule.map_span,Submodule.span_le]
  rintro _ ⟨x,hx,rfl⟩
  exact hk x hx

variable (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
variable (hγ : γ.val.charpoly=P.map (algebraMap ℤ ℚ))
local notation "Eval" => localOrbitalEval4 P v γ hγ
local notation "E" => localOrbitalCentralizerEquiv4 P v γ hγ
local notation "a₀" => embedFinitePlaceGL4 v γ
local notation "G" => FinitePlaceGL 4 v

/-- Native hyperspecial right cosets pulled back through the actual
rational cyclic-vector evaluation. -/
def orbitalMatrixLattice4 (g : G) : Submodule O B :=
  (matrixLattice g).map ((Eval).symm.restrictScalars O).toLinearMap

theorem orbitalMatrixLattice4_mem (g : G) (x : B) :
    x ∈ orbitalMatrixLattice4 P v γ hγ g ↔ Eval x ∈ matrixLattice g := by
  rw [orbitalMatrixLattice4,Submodule.mem_map]
  constructor
  · rintro ⟨y,hy,he⟩
    change (Eval).symm y=x at he
    rwa [←he,LinearEquiv.apply_symm_apply]
  · intro hx
    exact ⟨Eval x,hx,(Eval).symm_apply_apply x⟩

theorem orbitalMatrixLattice4_fg (g : G) : (orbitalMatrixLattice4 P v γ hγ g).FG :=
  (matrixLattice_fg g).map _

theorem orbitalMatrixLattice4_full (g : G) :
    Submodule.span F (orbitalMatrixLattice4 P v γ hγ g : Set B)=⊤ := by
  change Submodule.span F ((Eval).symm.toLinearMap '' (matrixLattice g : Set (Fin 4 → F)))=⊤
  rw [←Submodule.map_span,matrixLattice_full,Submodule.map_top,
    LinearMap.range_eq_top.mpr (Eval).symm.surjective]

theorem orbitalMatrixLattice4_eq_iff (g k : G) :
    orbitalMatrixLattice4 P v γ hγ g=orbitalMatrixLattice4 P v γ hγ k ↔
      g⁻¹*k ∈ Hyperspecial 4 v := by
  refine Iff.trans ?_ (matrixLattice_eq_iff g k)
  constructor
  · intro h
    ext y
    have he := SetLike.ext_iff.mp h ((Eval).symm y)
    rw [orbitalMatrixLattice4_mem,orbitalMatrixLattice4_mem,LinearEquiv.apply_symm_apply] at he
    exact he
  · intro h
    ext x
    rw [orbitalMatrixLattice4_mem,orbitalMatrixLattice4_mem,h]

/-- Having integral conjugated matrix entries is exactly stability
under multiplication by the true monogenic generator. -/
theorem orbitalMatrixLattice4_stable_iff (g : G) :
    g⁻¹*a₀*g ∈ GodementJacquet.integralMatrixTest v ↔
      ∀ x∈orbitalMatrixLattice4 P v γ hγ g,
        localOrbitalRoot4 P v*x ∈ orbitalMatrixLattice4 P v γ hγ g := by
  have he : g⁻¹*a₀*g ∈ GodementJacquet.integralMatrixTest v ↔
      matrixLattice (a₀*g) ≤ matrixLattice g := by
    rw [matrixLattice_le_iff,mul_assoc]
    rfl
  rw [he]
  constructor
  · intro h x hx
    rw [orbitalMatrixLattice4_mem, localOrbitalEval4_mul,localOrbitalRep4_root]
    exact h ((matrixLattice_mul_left a₀ g (Eval x)).mpr ((orbitalMatrixLattice4_mem P v γ hγ g x).mp hx))
  · intro h y hy
    let x := (Eval).symm ((a₀).inv *ᵥ y)
    have hx : x ∈ orbitalMatrixLattice4 P v γ hγ g := by
      apply (orbitalMatrixLattice4_mem P v γ hγ g x).mpr
      rw [show Eval x = (a₀).inv *ᵥ y from (Eval).apply_symm_apply _]
      apply (matrixLattice_mul_left a₀ g _).mp
      rwa [Matrix.mulVec_mulVec,(a₀).val_inv,Matrix.one_mulVec]
    have hh := (orbitalMatrixLattice4_mem P v γ hγ g _).mp (h x hx)
    rw [localOrbitalEval4_mul,localOrbitalRep4_root,show Eval x=(a₀).inv *ᵥ y from (Eval).apply_symm_apply _,
      Matrix.mulVec_mulVec,(a₀).val_inv,Matrix.one_mulVec] at hh
    exact hh

theorem orbitalMatrixLattice4_centralizer (g : G) (u : Bˣ) (x : B) :
    u.val*x ∈ orbitalMatrixLattice4 P v γ hγ ((E u).val*g) ↔
      x ∈ orbitalMatrixLattice4 P v γ hγ g := by
  rw [orbitalMatrixLattice4_mem,orbitalMatrixLattice4_mem,localOrbitalEval4_mul,
    ←localOrbitalCentralizerEquiv4_val,matrixLattice_mul_left]

end Local
end TruthMines.Results.GL4BeyondEndoscopy
