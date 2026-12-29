-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CompanionOrbitMeasure4
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import TruthMines.Results.GL4BeyondEndoscopy.NonVacuity

/-! # Finite cyclic partition on the genuine regular quartic orbit -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V3" => Fin 3→ℝ
local notation "V4" => Fin 4→ℝ
local notation "U4" => Fin 3→Fin 4→ℝ

def gridFrame4 (j : Fin 13) : M4 :=
  fun i k=>if k=0 then cyclicGridVector4 j i else if i=k then 1 else 0

theorem gridFrame4_det (j : Fin 13) : (gridFrame4 j).det=1 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [gridFrame4,cyclicGridVector4,Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]

def gridChange4 (j : Fin 13) : RealGL4 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (gridFrame4 j) (by rw [gridFrame4_det]; exact one_ne_zero)

theorem gridChange4_val (j : Fin 13) : (gridChange4 j).val=gridFrame4 j := rfl

theorem gridFrame4_mulVec (j : Fin 13) :
    gridFrame4 j *ᵥ (fun i : Fin 4=>if i=0 then 1 else 0) = cyclicGridVector4 j := by
  ext i
  simp [Matrix.mulVec,dotProduct,gridFrame4]

theorem cyclicFrameAt4_standard (A : M4) :
    cyclicFrameAt4 A (fun i : Fin 4=>if i=0 then 1 else 0)=krylovFrame4 A := by
  ext i j
  simp [cyclicFrameAt4,krylovFrame4,Matrix.mulVec,dotProduct]

theorem cyclicFrameAt4_conj (A : RealGL4) (G : RealGL4) (v : V4) :
    cyclicFrameAt4 (G*A*G⁻¹).val (G.val*ᵥv)=G.val*cyclicFrameAt4 A.val v := by
  have he (n : ℕ) : (G*A*G⁻¹)^n=G*A^n*G⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,pow_succ]; group
  ext i j
  unfold cyclicFrameAt4
  change (((G*A*G⁻¹).val)^j.val*ᵥ(G.val*ᵥv)) i =
    ∑ k : Fin 4,G.val i k*(A.val^j.val*ᵥv) k
  rw [Matrix.mulVec_mulVec,←Units.val_pow_eq_pow_val,←Units.val_mul,he]
  have h : G*A^j.val*G⁻¹*G=G*A^j.val := by group
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val,←Matrix.mulVec_mulVec,Matrix.mulVec, dotProduct]

theorem companionFrameOrbit4_krylov (b : V3) (c : ℝ) (hc : c≠0) (u : U4)
    (hu : (freeFrame4 u).det≠0) :
    krylovFrame4 (companionFrameOrbit4 b c hc u).val=freeFrame4 u := by
  let x : M4 := fun i=>if h : i.val<3 then u ⟨i.val,h⟩ else quarticCompanionCoeff4 b c
  have hframe : chartFrame4 x=freeFrame4 u := by
    rw [frame_eq_freeFrame4]
    congr 1
    funext i
    simp [x]
  have hcoeff : x 3=quarticCompanionCoeff4 b c := by simp [x]
  have he : (companionFrameOrbit4 b c hc u).val=quarticMatrixChart4 x := by
    unfold companionFrameOrbit4 quarticMatrixChart4 chartCompanion4
    rw [hframe,hcoeff,Units.val_mul,Units.val_mul,quarticCompanionGL4_val]
    rw [Matrix.GeneralLinearGroup.coe_inv,unitsOfMatrix4_val _ hu]
  rw [he,krylovFrame4_chart_eq x (hframe ▸ hu),hframe]

def orbitChart4 (j : Fin 13) (b : V3) (c : ℝ) (hc : c≠0) (u : U4) : RealGL4 :=
  gridChange4 j*companionFrameOrbit4 b c hc u*(gridChange4 j)⁻¹

theorem orbitChart4_cyclicDet (j : Fin 13) (b : V3) (c : ℝ) (hc : c≠0) (u : U4)
    (hu : (freeFrame4 u).det≠0) :
    (cyclicFrameAt4 (orbitChart4 j b c hc u).val (cyclicGridVector4 j)).det=(freeFrame4 u).det := by
  rw [←gridFrame4_mulVec j,←gridChange4_val,orbitChart4,cyclicFrameAt4_conj,
    cyclicFrameAt4_standard,companionFrameOrbit4_krylov b c hc u hu,Matrix.det_mul,
    gridChange4_val,gridFrame4_det,one_mul]

def cyclicDet4 (j : Fin 13) (A : M4) : ℝ := (cyclicFrameAt4 A (cyclicGridVector4 j)).det

def cyclicWeightDen4 (N : ℕ) (A : M4) : ℝ :=
  ∑ j : Fin 13,(cyclicDet4 j A)^(2*N)

def cyclicWeight4 (N : ℕ) (j : Fin 13) (A : M4) : ℝ :=
  (cyclicDet4 j A)^(2*N)/(cyclicWeightDen4 N A)

theorem cyclicWeightDen4_nonneg (N : ℕ) (A : M4) : 0≤cyclicWeightDen4 N A := by
  apply Finset.sum_nonneg
  intro j _
  rw [pow_mul]
  positivity

theorem exists_cyclicWeightDen4_lower : ∃ δ : ℝ,0<δ ∧ ∀ (N : ℕ) (b : V3) (c : ℝ) (hc : c≠0)
    (hD : quarticDiscPoly b c≠0) (G : RealGL4),
    δ^(2*N)*|quarticDiscPoly b c|^N≤cyclicWeightDen4 N (G*quarticCompanionGL4 b c hc*G⁻¹).val := by
  obtain ⟨δ,hδ,hg⟩ := exists_uniformCyclicFrame_orbit4
  refine ⟨δ,hδ,fun N b c hc hD G=>?_⟩
  obtain ⟨j,hj⟩ := hg b c hc hD G
  let A := (G*quarticCompanionGL4 b c hc*G⁻¹).val
  have he : (δ*Real.sqrt |quarticDiscPoly b c|)^(2*N)=δ^(2*N)*|quarticDiscPoly b c|^N := by
    rw [mul_pow,show (2*N)=2*N from rfl]
    congr 1
    rw [pow_mul,Real.sq_sqrt (abs_nonneg _)]
  rw [←he]
  apply (pow_le_pow_left₀ (by positivity) hj _).trans
  rw [←abs_pow,abs_of_nonneg (by rw [pow_mul]; positivity)]
  change (cyclicDet4 j A)^(2*N) ≤ ∑ k : Fin 13,(cyclicDet4 k A)^(2*N)
  exact Finset.single_le_sum (f:=fun k : Fin 13=>(cyclicDet4 k A)^(2*N)) (fun k _=>by rw [pow_mul]; positivity) (Finset.mem_univ j)

theorem cyclicWeightDen4_pos (N : ℕ) (b : V3) (c : ℝ) (hc : c≠0)
    (hD : quarticDiscPoly b c≠0) (G : RealGL4) :
    0<cyclicWeightDen4 N (G*quarticCompanionGL4 b c hc*G⁻¹).val := by
  obtain ⟨δ,hδ,h⟩ := exists_cyclicWeightDen4_lower
  exact (mul_pos (pow_pos hδ _) (pow_pos (abs_pos.mpr hD) _)).trans_le (h N b c hc hD G)

theorem cyclicWeight4_sum (N : ℕ) (A : M4) (h : cyclicWeightDen4 N A≠0) :
    (∑ j : Fin 13,cyclicWeight4 N j A)=1 := by
  unfold cyclicWeight4
  rw [←Finset.sum_div]
  exact div_self h

theorem cyclicDet4_contDiff (j : Fin 13) (r : ℕ∞) :
    ContDiff ℝ r (cyclicDet4 j) := by
  have hp (n : ℕ) (i k : Fin 4) : ContDiff ℝ r (fun A : M4=>(A^n) i k) := by
    have h1 : ContDiff ℝ r (fun A : M4=>A^n) := contDiff_id.pow n
    have h2 : ContDiff ℝ r (fun A : M4=>A i k) := (contDiff_matrix_entry4 i k).of_le (by exact_mod_cast (le_top : r≤⊤))
    exact h2.comp h1
  have hf (i k : Fin 4) : ContDiff ℝ r (fun A : M4=>cyclicFrameAt4 A (cyclicGridVector4 j) i k) := by
    simp only [cyclicFrameAt4,Matrix.mulVec,dotProduct]
    exact ContDiff.sum fun l _=>(hp k.val i l).mul contDiff_const
  unfold cyclicDet4
  simp only [Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  simp only [Fin.prod_univ_four]
  have h := (((hf (σ 0) 0).mul (hf (σ 1) 1)).mul (hf (σ 2) 2)).mul (hf (σ 3) 3)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simpa [hs] using h
  · simpa [hs] using h.neg

theorem cyclicWeightDen4_contDiff (N : ℕ) (r : ℕ∞) :
    ContDiff ℝ r (cyclicWeightDen4 N) := by
  unfold cyclicWeightDen4
  exact ContDiff.sum fun j _=>(cyclicDet4_contDiff j r).pow _

theorem cyclicDet4_measurable (j : Fin 13) : Measurable (cyclicDet4 j) := by
  have hc : Continuous (fun A : M4=>cyclicFrameAt4 A (cyclicGridVector4 j)) := by
    apply continuous_matrix
    intro i k
    simp only [cyclicFrameAt4,Matrix.mulVec,dotProduct]
    exact continuous_finset_sum _ fun l _=>((continuous_id.pow k.val).matrix_elem i l).mul continuous_const
  exact hc.matrix_det.measurable

theorem cyclicWeight4_measurable (N : ℕ) (j : Fin 13) : Measurable (cyclicWeight4 N j) := by
  exact ((cyclicDet4_measurable j).pow_const _).div
    (Finset.measurable_sum _ fun k _=>(cyclicDet4_measurable k).pow_const _)

end TruthMines.Results.GL4BeyondEndoscopy
