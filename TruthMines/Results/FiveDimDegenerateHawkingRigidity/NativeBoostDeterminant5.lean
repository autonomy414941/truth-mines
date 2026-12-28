/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostConnectionBounds5
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeBoostRankOneCLM5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) : Vec5→L[ℝ] ℝ :=
  let X:=proj4 x
  let Γ:=collingFactor4 S g X
  let ρ:=calR4 S g X
  let T:Vec5→L[ℝ] Vec4:=(tangentProj4CLM S X).comp spatialProj45CLM
  (Γ*ρ-1) • nativeDilationNormalCLM5 S x+ρ • ((fderiv ℝ (collingFactor4 S g) X).comp T)

lemma nativeBoostRankOne_apply5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x w : Vec5) :
    nativeBoostRankOneCLM5 S g x w=
      (collingFactor5 S g x*calR5 S g x-1)*⟪S.gradR4 (proj4 x),proj4 w⟫_ℝ+
      calR5 S g x*(fderiv ℝ (collingFactor4 S g) (proj4 x)) (S.tangentProj4 (proj4 x) (proj4 w)) := by
  unfold nativeBoostRankOneCLM5
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,nativeDilationNormalCLM_apply5,
    tangentProj4CLM_apply,spatialProj45CLM_apply,smul_eq_mul]
  rfl

lemma nativeBoostRankOne_vector5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x w : Vec5) :
    calibratedBoostVector5 S g x w=
      embed4_5 (w 0/calR5 S g x) (proj4 w+nativeBoostRankOneCLM5 S g x w • S.gradR4 (proj4 x)) := by
  unfold calibratedBoostVector5 calibratedBoostSpatial4
  rw [nativeBoostRankOne_apply5]
  unfold CompactT2HorizonShell3.tangentProj4
  change embed4_5 _ _=embed4_5 _ _
  congr 1
  rw [show collingFactor5 S g x=collingFactor4 S g (proj4 x) from rfl,
    show calR5 S g x=calR4 S g (proj4 x) from rfl]
  module

lemma nativeBoostRankOne_normal5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    nativeBoostRankOneCLM5 S g x (embed4_5 0 (S.gradR4 (proj4 x)))=
      collingFactor5 S g x*calR5 S g x-1 := by
  rw [nativeBoostRankOne_apply5,proj4_embed4_5,S.inner_gradR4_self hx]
  have ht : S.tangentProj4 (proj4 x) (S.gradR4 (proj4 x))=0 := by
    rw [←tangentProj4CLM_apply,tangentProj4CLM_normal S hx]
  rw [ht,map_zero,mul_zero,add_zero,mul_one]

/-- The actual boost has determinant precisely Γ, despite its
individual singular coefficients. This follows from the
rank-one matrix determinant lemma rather than a formal expansion
of the full five-dimensional determinant. -/
theorem nativeBoostFrame_det5 (S : CompactT2HorizonShell3) (g : Sym2Field5) {x : Vec5}
    (hx : x∈S.collarDomain5) (hρ : calR5 S g x≠0) :
    (nativeBoostFrameMatrix5 S g x).det=collingFactor5 S g x := by
  let L:=nativeBoostRankOneCLM5 S g x
  let u:=embed4_5 0 (S.gradR4 (proj4 x))
  let v:=fun j : Fin 5=>L (basisVec5 j)
  let d:=fun i : Fin 5=>if i=0 then (calR5 S g x)⁻¹ else 1
  let R:Matrix (Fin 5) (Fin 5) ℝ:=1+Matrix.replicateCol Unit (fun i=>u i)*Matrix.replicateRow Unit v
  have hM : nativeBoostFrameMatrix5 S g x=Matrix.diagonal d*R := by
    ext i j
    rw [Matrix.diagonal_mul,nativeBoostFrameMatrix_basis5,nativeBoostRankOne_vector5]
    unfold R d u v L
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.replicateCol_apply,Matrix.replicateRow_apply,
      Fintype.sum_unique,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [embed4_5,proj4,mkVec5,mkVec4,basisVec5,EuclideanSpace.single] <;> ring
  have hR : R.det=collingFactor5 S g x*calR5 S g x := by
    unfold R
    rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
    have he : v ⬝ᵥ (fun i=>u i)=L u := by
      unfold dotProduct v
      conv_rhs=>rw [vec5_eq_sum_proj_basis u,map_sum]
      simp only [map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun j _=>by rw [mul_comm]; rfl
    rw [he]
    unfold L u
    rw [nativeBoostRankOne_normal5 S g hx]
    ring
  rw [hM,Matrix.det_mul,Matrix.det_diagonal,hR]
  have hd : (∏ i,d i)=(calR5 S g x)⁻¹ := by
    rw [Fin.prod_univ_succ]
    simp [d]
  rw [hd]
  field_simp [hρ]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
