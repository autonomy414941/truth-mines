-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrbitalIntegralLattice4
public import TruthMines.Results.GL4BeyondEndoscopy.RegularCentralizerUnitCompact4

/-! # Exact integral-unit normalization in local characteristic coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Module Set
open scoped Classical Matrix Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.IntegralLattice

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)
variable (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
variable (hγ : γ.val.charpoly=P.map (algebraMap ℤ ℚ))
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => monogenicLocalProductIntegers4 P v
local notation "W" => Place.Above (algebraMap ℚ (monogenicRationalAlgebra4 P)) (Place.fin v)
local notation "Rep" => localOrbitalRep4 P v γ hγ
local notation "Eval" => localOrbitalEval4 P v γ hγ
local notation "E" => localOrbitalCentralizerEquiv4 P v γ hγ

@[reducible] local instance localUnitAboveAlgebra4 (w : W) : NormedAlgebra F w.val.Completion := Place.Above.algebra w
attribute [local instance] Place.Above.finite
local instance localUnitAboveUltra4 (w : W) : IsUltrametricDist w.val.Completion := by
  obtain ⟨z,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ (monogenicRationalAlgebra4 P)) v).surjective w
  change IsUltrametricDist (Place.Completion (Place.fin z.val))
  infer_instance

theorem localOrbitalRep4_injective : Function.Injective Rep := by
  intro x y h
  apply (localOrbitalEval4 P v γ hγ).injective
  rw [localOrbitalEval4_apply,localOrbitalEval4_apply,h]

/-- Integral characteristic coefficients force actual integrality in
every component of the genuine completed field product. -/
theorem localOrbitalRep4_integral (x : B) (hx : ∀ j, ‖(Rep x).charpoly.coeff j‖≤1) : x ∈ Z := by
  let p := (Rep x).charpoly
  have hroot : Polynomial.aeval x p=0 := by
    apply localOrbitalRep4_injective P v γ hγ
    rw [←Polynomial.aeval_algHom_apply,map_zero,Matrix.aeval_self_charpoly]
  have hl : p ∈ lifts (algebraMap O F) := by
    rw [lifts_iff_coeff_lifts]
    exact fun j => ⟨⟨_,Local.mem_integers.mpr (hx j)⟩,rfl⟩
  obtain ⟨q,hq,_,hm⟩ := lifts_and_natDegree_eq_and_monic hl (Rep x).charpoly_monic
  apply (localProduct_mem_integer4 P v x).mpr
  intro w
  apply (Local.isIntegral_iff_norm_le (Algebra.IsAlgebraic.isAlgebraic (R := F) (x w))).mp
  refine ⟨q,hm,?_⟩
  rw [←aeval_def,← aeval_map_algebraMap F, hq]
  have hw := congrArg (Pi.evalAlgHom F (fun w : W => w.val.Completion) w) hroot
  rw [←Polynomial.aeval_algHom_apply,map_zero] at hw
  exact hw

private theorem inverseIntegralCharpoly4 (g : Matrix.GeneralLinearGroup (Fin 4) F)
    (hc : ∀ j, ‖g.val.charpoly.coeff j‖≤1) (hd : ‖g.val.det‖=1) :
    ∀ j, ‖g.inv.charpoly.coeff j‖≤1 := by
  intro j
  rw [show g.inv = g.val⁻¹ from Matrix.coe_units_inv g,
    Matrix.charpoly_inv _ g.isUnit, ←Matrix.reverse_charpoly]
  rw [Ring.inverse_eq_inv]
  norm_num [Polynomial.C_mul',Polynomial.coeff_C_mul,norm_mul,norm_inv,hd,coeff_reverse,hc]

/-- The normalized maximal-order product is represented by a full
hyperspecial lattice in the actual four-dimensional vector space. -/
theorem exists_localOrbitalIntegerMatrix4 :
    ∃ g : FinitePlaceGL 4 v, matrixLattice g =
      (localProductIntegerLattice4 P v).map ((localOrbitalEval4 P v γ hγ).restrictScalars O).toLinearMap := by
  let N := localProductIntegerLattice4 P v
  let M := N.map ((localOrbitalEval4 P v γ hγ).restrictScalars O).toLinearMap
  have hf : M.FG := (localProductIntegerLattice4_fg P v).map _
  have hs : Submodule.span F (M : Set (Fin 4 → F))=⊤ := by
    change Submodule.span F ((localOrbitalEval4 P v γ hγ).toLinearMap '' (N : Set B))=⊤
    rw [←Submodule.map_span,localProductIntegerLattice4_full P v,Submodule.map_top,
      LinearMap.range_eq_top.mpr (localOrbitalEval4 P v γ hγ).surjective]
  exact exists_matrixLattice4 M ⟨hf,hs⟩

/-- In the genuine centralizer, the frozen integral characteristic-unit
locus is exactly the maximal integer product's unit group. -/
theorem localOrbitalUnitLocus4 (u : Bˣ) :
    E u ∈ integralCentralizerUnits4 v γ ↔
      u.val ∈ Z ∧ u.inv ∈ Z := by
  constructor
  · intro h
    have hc := h.1
    have hd := h.2
    refine ⟨localOrbitalRep4_integral P v γ hγ u.val ?_,
      localOrbitalRep4_integral P v γ hγ u.inv ?_⟩
    · rw [←localOrbitalCentralizerEquiv4_val]
      exact hc
    · rw [show u.inv = (u⁻¹).val from rfl,←localOrbitalCentralizerEquiv4_val,map_inv]
      exact inverseIntegralCharpoly4 v (E u).val hc hd
  · rintro ⟨hu,hui⟩
    obtain ⟨g,hg⟩ := exists_localOrbitalIntegerMatrix4 P v γ hγ
    let t := (E u).val
    have hs : g⁻¹*t*g ∈ Hyperspecial 4 v := by
      apply (matrixLattice_preserves_iff g t).mpr
      constructor
      · intro y hy
        rw [hg] at hy ⊢
        obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hy
        refine Submodule.mem_map.mpr ⟨u.val*z,(monogenicLocalProductIntegers4 P v).mul_mem hu hz,?_⟩
        change Eval (u.val*z)=t.val *ᵥ Eval z
        rw [localOrbitalEval4_mul,←localOrbitalCentralizerEquiv4_val]
      · intro y hy
        rw [hg] at hy ⊢
        obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hy
        refine Submodule.mem_map.mpr ⟨u.inv*z,(monogenicLocalProductIntegers4 P v).mul_mem hui hz,?_⟩
        change Eval (u.inv*z)=t.inv *ᵥ Eval z
        rw [localOrbitalEval4_mul,show u.inv=(u⁻¹).val from rfl,
          ←localOrbitalCentralizerEquiv4_val,map_inv]
        rfl
    let f := g⁻¹*t*g
    have hpoly : f.val.charpoly=t.val.charpoly := by
      simpa only [f,inv_inv] using gl4_groupConj_charpoly g⁻¹ t
    have hd : f.val.det=t.val.det := Matrix.det_units_conj' g t.val
    let A := localMatrixLift4 F f.val (finitePlaceIntegralEntryNorm v hs)
    have hA : A.map (O).toSubring.subtype = f.val := rfl
    constructor
    · intro j
      change ‖t.val.charpoly.coeff j‖≤1
      rw [←hpoly,←hA,Matrix.charpoly_map,Polynomial.coeff_map]
      exact Local.mem_integers.mp (A.charpoly.coeff j).property
    · change ‖t.val.det‖=1
      rw [←hd]
      exact finitePlaceIntegralSubgroup_norm_det v hs

end Local
end TruthMines.Results.GL4BeyondEndoscopy
