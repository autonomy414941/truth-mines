/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Real two-dimensional singular frames for EF2

Use the actual real Hermitian spectral theorem for AᵀA, then
normalize the nonzero columns of AV. A missing rank-one column
is completed by the perpendicular real vector. Both basis changes
are genuinely orthogonal. The zero matrix case is harmless and
does not assume an invertible differential. -/

@[expose] public noncomputable section
open Matrix
open scoped Matrix
namespace TruthMines.Results.KerrDeSitterUniqueness

abbrev EF2Mat := Matrix (Fin 2) (Fin 2) ℝ

private theorem ef2_orthogonal_columns_complete (W:EF2Mat)(s:Fin 2→ℝ)
    (_hs:∀i,0≤s i)(hG:Wᵀ*W=Matrix.diagonal (fun i=>s i^2)):
    ∃ U:EF2Mat,Uᵀ*U=1 ∧ Uᵀ*W=Matrix.diagonal s:=by
  have h00:W 0 0^2+W 1 0^2=s 0^2:=by
    have H:=congrFun (congrFun hG 0) 0
    simpa [Matrix.mul_apply,Fin.sum_univ_two,pow_two] using H
  have h11:W 0 1^2+W 1 1^2=s 1^2:=by
    have H:=congrFun (congrFun hG 1) 1
    simpa [Matrix.mul_apply,Fin.sum_univ_two,pow_two] using H
  have h01:W 0 0*W 0 1+W 1 0*W 1 1=0:=by
    have H:=congrFun (congrFun hG 0) 1
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using H
  by_cases h0:s 0=0
  · have z00:W 0 0=0:=by rw [h0] at h00; nlinarith [sq_nonneg (W 0 0),sq_nonneg (W 1 0)]
    have z10:W 1 0=0:=by rw [h0] at h00; nlinarith [sq_nonneg (W 0 0),sq_nonneg (W 1 0)]
    by_cases h1:s 1=0
    · have z01:W 0 1=0:=by rw [h1] at h11; nlinarith [sq_nonneg (W 0 1),sq_nonneg (W 1 1)]
      have z11:W 1 1=0:=by rw [h1] at h11; nlinarith [sq_nonneg (W 0 1),sq_nonneg (W 1 1)]
      refine ⟨1,by simp,?_⟩
      rw [Matrix.transpose_one,one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [z00,z01,z10,z11,h0,h1]
    · let U:EF2Mat:=!![-W 1 1/s 1,W 0 1/s 1;W 0 1/s 1,W 1 1/s 1]
      refine ⟨U,?_,?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [U,Matrix.mul_apply,Fin.sum_univ_two] <;>
          field_simp [h1] <;> nlinarith only [h11]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [U,Matrix.mul_apply,Fin.sum_univ_two,z00,z10,h0] <;>
          field_simp [h1] <;> nlinarith only [h11]
  · by_cases h1:s 1=0
    · have z01:W 0 1=0:=by rw [h1] at h11; nlinarith [sq_nonneg (W 0 1),sq_nonneg (W 1 1)]
      have z11:W 1 1=0:=by rw [h1] at h11; nlinarith [sq_nonneg (W 0 1),sq_nonneg (W 1 1)]
      let U:EF2Mat:=!![W 0 0/s 0,-W 1 0/s 0;W 1 0/s 0,W 0 0/s 0]
      refine ⟨U,?_,?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [U,Matrix.mul_apply,Fin.sum_univ_two] <;>
          field_simp [h0] <;> nlinarith only [h00]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [U,Matrix.mul_apply,Fin.sum_univ_two,z01,z11,h1] <;>
          field_simp [h0] <;> nlinarith only [h00]
    · let U:EF2Mat:=!![W 0 0/s 0,W 0 1/s 1;W 1 0/s 0,W 1 1/s 1]
      refine ⟨U,?_,?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [U,Matrix.mul_apply,Fin.sum_univ_two] <;>
          field_simp [h0,h1] <;> nlinarith only [h00,h11,h01]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [U,Matrix.mul_apply,Fin.sum_univ_two] <;>
          field_simp [h0,h1] <;> nlinarith only [h00,h11,h01]

/-- Actual real singular frames of a two-by-two matrix, including
rank one and rank zero. No complex unitary basis is substituted
for the required real orthogonal frames. -/
theorem ef2_real_singular_frames (A:EF2Mat):
    ∃ U V:EF2Mat,∃s:Fin 2→ℝ,
      Uᵀ*U=1 ∧ U*Uᵀ=1 ∧ Vᵀ*V=1 ∧ V*Vᵀ=1 ∧
      (∀i,0≤s i) ∧ Uᵀ*A*V=Matrix.diagonal s:=by
  let H:=Aᴴ*A
  let hH:Matrix.IsHermitian H:=Matrix.isHermitian_conjTranspose_mul_self A
  let V:EF2Mat:=hH.eigenvectorUnitary
  let s:Fin 2→ℝ:=fun i=>Real.sqrt (hH.eigenvalues i)
  have hs(i:Fin 2):0≤s i:=Real.sqrt_nonneg _
  have hs2(i:Fin 2):s i^2=hH.eigenvalues i:=
    Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i)
  have hV:Vᵀ*V=1:=by
    have E:star V*V=1:=Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using E
  have hV':V*Vᵀ=1:=by
    have E:V*star V=1:=Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using E
  have hDiag:Vᵀ*H*V=Matrix.diagonal (fun i=>hH.eigenvalues i):=by
    have E:=hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,V,
      Function.comp_def,Matrix.mul_assoc] using E
  let W:=A*V
  have hG:Wᵀ*W=Matrix.diagonal (fun i=>s i^2):=by
    simp_rw [hs2]
    calc
      _ = Vᵀ*H*V:=by simp [W,H,Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := hDiag
  obtain ⟨U,hU,hD⟩:=ef2_orthogonal_columns_complete W s hs hG
  refine ⟨U,V,s,hU,mul_eq_one_comm.mp hU,hV,hV',hs,?_⟩
  rw [Matrix.mul_assoc]
  exact hD

end TruthMines.Results.KerrDeSitterUniqueness
end
