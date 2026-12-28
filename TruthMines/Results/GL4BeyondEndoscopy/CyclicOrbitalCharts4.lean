-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CyclicFrameUniformGrid4
public import TruthMines.Results.GL4BeyondEndoscopy.RealOrbitalFrameFormula4

/-! # Uniform true cyclic chart selection for every regular real companion orbit -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Set Filter
open scoped Classical Matrix BigOperators Polynomial ComplexConjugate
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "C4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "V4" => Fin 4→ℝ
local notation "V3" => Fin 3→ℝ

theorem exists_complexVieta4 (b : V3) (c : ℝ) (hc : c≠0) (hD : quarticDiscPoly b c≠0) :
    ∃ z : Fin 4→ℂ,(fun i=>(b i:ℂ))=vietaQuarticB (z 0) (z 1) (z 2) (z 3) ∧
      (c:ℂ)=z 0*z 1*z 2*z 3 := by
  obtain ⟨_,hex,_,_,_⟩ := clause3_quarticSignature_partition (fun _=>0) b c hD hc
  rcases hex with ⟨_,⟨_,u,rfl⟩,ht⟩|⟨_,⟨_,⟨a,d,z⟩,rfl⟩,ht⟩|⟨_,⟨_,⟨z,w⟩,rfl⟩,ht⟩
  · let z : Fin 4→ℂ := fun i=>((u i:ℝ):ℂ)
    have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) ht
    rw [charpoly_splitTorusHom4,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
      map_steinbergCharPoly4] at h
    simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] at h
    rw [steinbergCharPoly4_vieta] at h
    obtain ⟨hb,hd⟩ := steinbergCharPoly4_inj h
    exact ⟨z,hb.symm,hd.symm⟩
  · exact ⟨![(a:ℝ),(d:ℝ),z.val,conj z.val],mixedVieta4 a.val d.val z.val b c ht⟩
  · exact ⟨![z.val,conj z.val,w.val,conj w.val],ellipticVieta4 z.val w.val b c ht⟩

def rowWeight4 (P : C4) (i : Fin 4) : ℝ := ∑ j : Fin 4,‖P i j‖

theorem rowWeight4_pos (P : C4) (hP : P.det≠0) (i : Fin 4) : 0<rowWeight4 P i := by
  by_contra! h
  apply hP
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  apply norm_eq_zero.mp
  exact le_antisymm ((Finset.single_le_sum (fun k _=>norm_nonneg (P i k)) (Finset.mem_univ j)).trans h) (norm_nonneg _)

def normalizeRows4 (P : C4) : C4 := Matrix.diagonal (fun i=>((rowWeight4 P i:ℝ):ℂ)⁻¹)*P

theorem normalizeRows4_mem (P : C4) (hP : P.det≠0) : normalizeRows4 P∈normalizedRows4 := by
  intro i
  have h := rowWeight4_pos P hP i
  simp only [normalizeRows4,Matrix.diagonal_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  rw [←Finset.mul_sum,show (∑ j : Fin 4,‖P i j‖)=rowWeight4 P i from rfl,inv_mul_cancel₀ h.ne']

theorem normalizeRows4_intertwines (P A : C4) (z : Fin 4→ℂ) (h : P*A=Matrix.diagonal z*P) :
    normalizeRows4 P*A=Matrix.diagonal z*normalizeRows4 P := by
  let d : Fin 4→ℂ := fun i=>((rowWeight4 P i:ℝ):ℂ)⁻¹
  have hdiag : Matrix.diagonal d*Matrix.diagonal z=Matrix.diagonal z*Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i=>mul_comm (d i) (z i))
  change Matrix.diagonal d*P*A=Matrix.diagonal z*(Matrix.diagonal d*P)
  rw [mul_assoc,h,←mul_assoc,hdiag,mul_assoc]

theorem companionDiagonalizer4 (b : V3) (c : ℝ) (hc : c≠0) (hD : quarticDiscPoly b c≠0)
    (G : RealGL4) :
    ∃ P : C4,∃ z : Fin 4→ℂ,P.det≠0 ∧
      P*((G*quarticCompanionGL4 b c hc*G⁻¹).val.map Complex.ofRealHom)=Matrix.diagonal z*P ∧
      ‖(Matrix.vandermonde z).det‖=Real.sqrt |quarticDiscPoly b c| := by
  obtain ⟨z,hb,hc'⟩ := exists_complexVieta4 b c hc hD
  let S := Matrix.vandermonde z
  have hS : ‖S.det‖=Real.sqrt |quarticDiscPoly b c| := vandermonde_norm_eq_sqrt_disc4 b c z hb hc'
  have hS0 : S.det≠0 := norm_pos_iff.mp (by rw [hS]; exact Real.sqrt_pos.mpr (abs_pos.mpr hD))
  let P := S*((G⁻¹).val.map Complex.ofRealHom)
  have hg : ((G⁻¹).val.map Complex.ofRealHom).det≠0 := by
    rw [show ((G⁻¹).val.map Complex.ofRealHom).det=(((G⁻¹).val.det:ℝ):ℂ) from (RingHom.map_det Complex.ofRealHom _).symm]
    exact Complex.ofReal_ne_zero.mpr (G⁻¹).det_ne_zero
  refine ⟨P,z,by unfold P; rw [Matrix.det_mul]; exact mul_ne_zero hS0 hg,?_,hS⟩
  have hC : S*((quarticCompanionGL4 b c hc).val.map Complex.ofRealHom)=Matrix.diagonal z*S := by
    rw [quarticCompanionGL4_val]
    have he : (companionMatrix4 (quarticCompanionCoeff4 b c)).map Complex.ofRealHom=
        companionMatrix4 (quarticCompanionCoeff4 (fun i=>(b i:ℂ)) (c:ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [companionMatrix4,quarticCompanionCoeff4]
    rw [he]
    apply vandermonde_mul_companion4
    intro i
    rw [congrFun hb 0,congrFun hb 1,congrFun hb 2,hc']
    exact vieta_root4 z i
  have hr : ((G⁻¹).val.map Complex.ofRealHom)*(G.val.map Complex.ofRealHom)=1 := by
    rw [←Matrix.map_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.map_one] <;> simp
  calc
    _ = S*((quarticCompanionGL4 b c hc).val.map Complex.ofRealHom)*((G⁻¹).val.map Complex.ofRealHom) := by
      unfold P
      simp only [Units.val_mul,Matrix.map_mul]
      calc _=S*(((G⁻¹).val.map Complex.ofRealHom)*(G.val.map Complex.ofRealHom))*
          ((quarticCompanionGL4 b c hc).val.map Complex.ofRealHom)*((G⁻¹).val.map Complex.ofRealHom) := by simp only [mul_assoc]
        _=_ := by rw [hr,mul_one]
    _ = _ := by rw [hC,mul_assoc]

/-- A bona fide regular companion orbit admits a cyclic frame bounded
below by its actual discriminant, everywhere on the orbit. -/
theorem exists_uniformCyclicFrame_orbit4 : ∃ δ : ℝ,0<δ ∧ ∀ (b : V3) (c : ℝ) (hc : c≠0)
    (hD : quarticDiscPoly b c≠0) (G : RealGL4),
    ∃ j : Fin 13,δ*Real.sqrt |quarticDiscPoly b c| ≤
      |(cyclicFrameAt4 (G*quarticCompanionGL4 b c hc*G⁻¹).val (cyclicGridVector4 j)).det| := by
  obtain ⟨δ,hδ,hg⟩ := exists_uniformCyclicFrame4
  refine ⟨δ,hδ,fun b c hc hD G=>?_⟩
  obtain ⟨P,z,hP,hI,hS⟩ := companionDiagonalizer4 b c hc hD G
  obtain ⟨j,hj⟩ := hg (G*quarticCompanionGL4 b c hc*G⁻¹).val (normalizeRows4 P) z
    (normalizeRows4_mem P hP) (normalizeRows4_intertwines P _ z hI)
  exact ⟨j,hS ▸ hj⟩

end TruthMines.Results.GL4BeyondEndoscopy
