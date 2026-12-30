/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonAxisSpin
import Mathlib.Tactic.Ring

/-!
# Sitewise spin similarity of the actual Wilson matrix

The full finite matrix is kept on its original site-spin index type.
Spin multiplication is local at each site, so the explicit axis
Clifford similarity preserves its determinant exactly.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped BigOperators Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Lift a spin matrix diagonally over all lattice sites. -/
def siteSpinLift (L : Fin 4 → ℕ) (S : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ :=
  fun p q ↦ if p.1 = q.1 then S p.2 q.2 else 0

/-- The actual spin block at an ordered pair of sites. -/
def siteSpinBlock (D : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ)
    (x y : Site4D L) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j ↦ D (x, i) (y, j)

theorem siteSpinBlock_left (S : Matrix (Fin 4) (Fin 4) ℂ)
    (D : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ) (x y : Site4D L) :
    siteSpinBlock (siteSpinLift L S * D) x y = S * siteSpinBlock D x y := by
  ext i j
  change (∑ z : Site4D L × Fin 4, siteSpinLift L S (x,i) z * D z (y,j)) =
    ∑ k : Fin 4, S i k * D (x,k) (y,j)
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_eq_single x ?_ ?_) ?_
  · intro z _ hn
    apply Finset.sum_eq_zero
    intro k _
    simp [siteSpinLift, Ne.symm hn]
  · simp
  · simp [siteSpinLift]

theorem siteSpinBlock_right (S : Matrix (Fin 4) (Fin 4) ℂ)
    (D : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ) (x y : Site4D L) :
    siteSpinBlock (D * siteSpinLift L S) x y = siteSpinBlock D x y * S := by
  ext i j
  change (∑ z : Site4D L × Fin 4, D (x,i) z * siteSpinLift L S z (y,j)) =
    ∑ k : Fin 4, D (x,i) (y,k) * S k j
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_eq_single y ?_ ?_) ?_
  · intro z _ hn
    apply Finset.sum_eq_zero
    intro k _
    simp [siteSpinLift, hn]
  · simp
  · simp [siteSpinLift]

omit [∀ μ, NeZero (L μ)] in
theorem siteSpinBlock_lift (S : Matrix (Fin 4) (Fin 4) ℂ) (x y : Site4D L) :
    siteSpinBlock (siteSpinLift L S) x y = if x = y then S else 0 := by
  ext i j
  by_cases h : x = y <;> simp [siteSpinBlock, siteSpinLift, h]

theorem siteSpinLift_mul (S T : Matrix (Fin 4) (Fin 4) ℂ) :
    siteSpinLift L S * siteSpinLift L T = siteSpinLift L (S * T) := by
  ext p q
  have h := congrFun (congrFun (siteSpinBlock_left S (siteSpinLift L T) p.1 q.1) p.2) q.2
  rw [siteSpinBlock_lift] at h
  change (siteSpinLift L S * siteSpinLift L T) (p.1,p.2) (q.1,q.2) =
    _ at h
  change (siteSpinLift L S * siteSpinLift L T) (p.1,p.2) (q.1,q.2) =
    siteSpinLift L (S*T) (p.1,p.2) (q.1,q.2)
  by_cases he : p.1 = q.1
  · rw [h, ite_eq_left he]
    exact (ite_eq_left he).symm
  · rw [h, ite_eq_right he, Matrix.mul_zero]
    exact (ite_eq_right he).symm

omit [∀ μ, NeZero (L μ)] in
theorem siteSpinLift_one :
    siteSpinLift L (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  ext p q
  simp [siteSpinLift, Matrix.one_apply, Prod.ext_iff]
  by_cases h : p.1 = q.1 <;> simp [h]

/-- Matrix-valued Wilson hopping block, in any actual spin basis. -/
def wilsonMatrixSpinBlock (G : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ)
    (U : Link4D L → ℂ) (x y : Site4D L) : Matrix (Fin 4) (Fin 4) ℂ :=
  (if x = y then 1 else 0) - (κ : ℂ) • ∑ μ : Fin 4,
    ((if y = shiftSite x μ then U (x, μ) • (1 + G μ) else 0) +
      (if x = shiftSite y μ then star (U (y, μ)) • (1 - G μ) else 0))

/-- The resulting genuine site-spin matrix. -/
def wilsonSpinMatrix (G : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ)
    (U : Link4D L → ℂ) : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ :=
  fun p q ↦ wilsonMatrixSpinBlock G κ U p.1 q.1 p.2 q.2

omit [∀ μ, NeZero (L μ)] in
theorem wilsonSpinMatrix_entry (G : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ)
    (U : Link4D L → ℂ) (p q : Site4D L × Fin 4) :
    wilsonSpinMatrix G κ U p q =
      (if p = q then (1 : ℂ) else 0) - (κ : ℂ) *
        ∑ μ : Fin 4,
          ((if q.1 = shiftSite p.1 μ then U (p.1, μ) * (1 + G μ) p.2 q.2 else 0) +
           (if p.1 = shiftSite q.1 μ then star (U (q.1, μ)) * (1 - G μ) p.2 q.2 else 0)) := by
  unfold wilsonSpinMatrix wilsonMatrixSpinBlock
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.add_apply]
  have hdiag : (if p.1 = q.1 then (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0) p.2 q.2 =
      if p = q then (1 : ℂ) else 0 := by
    by_cases h : p.1 = q.1 <;> simp [h, Matrix.one_apply, Prod.ext_iff]
  rw [hdiag]
  congr 2
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hf : (if q.1 = shiftSite p.1 μ then U (p.1,μ) • (1 + G μ) else 0) p.2 q.2 =
      if q.1 = shiftSite p.1 μ then U (p.1,μ) * (1 + G μ) p.2 q.2 else 0 := by
    split_ifs <;> rfl
  have hb : (if p.1 = shiftSite q.1 μ then star (U (q.1,μ)) • (1 - G μ) else 0) p.2 q.2 =
      if p.1 = shiftSite q.1 μ then star (U (q.1,μ)) * (1 - G μ) p.2 q.2 else 0 := by
    split_ifs <;> rfl
  rw [hf, hb]
  rfl

omit [∀ μ, NeZero (L μ)] in
theorem wilsonSpinMatrix_original (κ : ℝ) (U : Link4D L → ℂ) :
    wilsonSpinMatrix euclideanGamma κ U = wilsonLinkMatrix κ U := by
  ext p q
  rw [wilsonSpinMatrix_entry]
  rfl

omit [∀ μ, NeZero (L μ)] in
private theorem spinChange_block (α : Fin 4) (κ : ℝ) (U : Link4D L → ℂ)
    (x y : Site4D L) :
    axisSpinChangeInv α * wilsonMatrixSpinBlock euclideanGamma κ U x y * axisSpinChange α =
      wilsonMatrixSpinBlock (axisGamma α) κ U x y := by
  let T := axisSpinChangeInv α
  let S := axisSpinChange α
  have hTS : T * S = 1 := axisSpinChange_inv_mul α
  have hplus (μ : Fin 4) : T * (1 + euclideanGamma μ) * S = 1 + axisGamma α μ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hTS]
    rfl
  have hminus (μ : Fin 4) : T * (1 - euclideanGamma μ) * S = 1 - axisGamma α μ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hTS]
    rfl
  unfold wilsonMatrixSpinBlock
  change T * _ * S = _
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hdiag : T * (if x = y then 1 else 0) * S =
      (if x = y then 1 else 0) := by
    by_cases h : x = y <;> simp [h, hTS]
  rw [hdiag, Finset.mul_sum, Finset.sum_mul]
  congr 2
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Matrix.mul_add, Matrix.add_mul]
  have hp : T * (if y = shiftSite x μ then U (x, μ) • (1 + euclideanGamma μ) else 0) * S =
      (if y = shiftSite x μ then U (x, μ) • (1 + axisGamma α μ) else 0) := by
    by_cases h : y = shiftSite x μ
    · rw [ite_eq_left h, ite_eq_left h, Matrix.mul_smul, Matrix.smul_mul, hplus]
    · simp [h]
  have hm : T * (if x = shiftSite y μ then star (U (y, μ)) • (1 - euclideanGamma μ) else 0) * S =
      (if x = shiftSite y μ then star (U (y, μ)) • (1 - axisGamma α μ) else 0) := by
    by_cases h : x = shiftSite y μ
    · rw [ite_eq_left h, ite_eq_left h, Matrix.mul_smul, Matrix.smul_mul, hminus]
    · simp [h]
  rw [hp, hm]

/-- Equality of the true site-spin similarity with the axis-basis
matrix. -/
theorem wilsonSpinMatrix_axisChange (α : Fin 4) (κ : ℝ) (U : Link4D L → ℂ) :
    siteSpinLift L (axisSpinChangeInv α) * wilsonLinkMatrix κ U *
      siteSpinLift L (axisSpinChange α) =
      wilsonSpinMatrix (axisGamma α) κ U := by
  ext p q
  have h₁ := siteSpinBlock_right (axisSpinChange α)
    (siteSpinLift L (axisSpinChangeInv α) * wilsonLinkMatrix κ U) p.1 q.1
  rw [siteSpinBlock_left] at h₁
  rw [← wilsonSpinMatrix_original (κ:=κ) U (L:=L)] at h₁
  have h₂ := spinChange_block α κ U p.1 q.1
  have he : siteSpinBlock (wilsonSpinMatrix euclideanGamma κ U) p.1 q.1 =
      wilsonMatrixSpinBlock euclideanGamma κ U p.1 q.1 := rfl
  rw [he, h₂] at h₁
  rw [← wilsonSpinMatrix_original κ U]
  exact congrFun (congrFun h₁ p.2) q.2

theorem wilsonSpinMatrix_axis_det (α : Fin 4) (κ : ℝ) (U : Link4D L → ℂ) :
    (wilsonSpinMatrix (axisGamma α) κ U).det = (wilsonLinkMatrix κ U).det := by
  let T := siteSpinLift L (axisSpinChangeInv α)
  let S := siteSpinLift L (axisSpinChange α)
  have hST : T * S = 1 := by
    unfold T S
    rw [siteSpinLift_mul, axisSpinChange_inv_mul, siteSpinLift_one]
  have hdet : T.det * S.det = 1 := by rw [← Matrix.det_mul, hST, Matrix.det_one]
  rw [← wilsonSpinMatrix_axisChange, Matrix.det_mul, Matrix.det_mul]
  change T.det * (wilsonLinkMatrix κ U).det * S.det = _
  calc
    _ = (wilsonLinkMatrix κ U).det * (T.det * S.det) := by ring
    _ = _ := by rw [hdet, mul_one]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
