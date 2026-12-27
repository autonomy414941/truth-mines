module

public import TruthMines.Results.VacuumCurvatureContinuation.KasnerMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The temporal connection of the Kasner metric -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.Results.VacuumCumulativeContinuation
namespace Kasner

theorem inverse (p : V) :
    (gK p)⁻¹ = Matrix.diagonal (fun a : Idx =>
      if a = 0 then -((scale 0 (p 0)) ^ 2)⁻¹ else ((scale a (p 0)) ^ 2)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  unfold gK diagonalTimeMetric4
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    have h := (positive i (p 0)).ne'
    by_cases hi : i = 0
    · subst i
      simp [h]
    simp [hi,h]
  simp [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]

theorem spatial_const (p : V) (i j k : Idx) (hi : i ≠ 0) :
    dx i (fun q => gK q j k) p = 0 := by
  by_cases hj : j = k
  · subst k
    simp only [gK,diagonalTimeMetric4,Matrix.diagonal_apply_eq]
    by_cases hz : j = 0
    · subst j
      simpa [hi] using time_deriv p
        ((((diff 0).differentiable (by simp) (p 0)).hasDerivAt.pow 2).neg) i
    simpa [hz,hi] using time_deriv p
      (((diff j).differentiable (by simp) (p 0)).hasDerivAt.pow 2) i
  simp only [gK,diagonalTimeMetric4,Matrix.diagonal_apply_ne _ hj]
  exact pderivE4_const _ _ _

theorem cross_const (p : V) (i j k : Idx) (hjk : j ≠ k) :
    dx i (fun q => gK q j k) p = 0 := by
  simp only [gK,diagonalTimeMetric4,Matrix.diagonal_apply_ne _ hjk]
  exact pderivE4_const _ _ _

theorem symbols (p : V) (i a : Idx) :
    Coordinate.christoffel dx gK p i 0 a =
      if i = a then deriv (scale a) (p 0) / scale a (p 0) else 0 := by
  rw [Coordinate.christoffel,inverse,Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
    by_cases hi : i = a
    · subst i
      rw [ite_eq_left rfl,add_sub_cancel_right]
      simp only [gK,diagonalTimeMetric4,Matrix.diagonal_apply_eq]
      have hd := ((diff a).differentiable (by simp) (p 0)).hasDerivAt.pow 2
      have hn := (positive a (p 0)).ne'
      by_cases ha : a = 0
      · subst a
        have he := time_deriv p hd.neg 0
        simp only [Pi.neg_apply,Pi.pow_apply,↓reduceIte] at he
        simp only [↓reduceIte,he]
        field_simp
        ring
      have he := time_deriv p hd 0
      simp only [Pi.pow_apply,↓reduceIte] at he
      simp only [ha,↓reduceIte,he]
      field_simp
      ring
    rw [cross_const p 0 a i (Ne.symm hi),ite_eq_right hi]
    have zero (j k : Idx) (hne : j ≠ k) : dx j (fun q => gK q 0 k) p = 0 := by
      by_cases hj : j = 0
      · subst j
        exact cross_const _ _ _ _ hne
      exact spatial_const _ _ _ _ hj
    rw [zero _ _ (Ne.symm hi),zero _ _ hi]
    ring
  · intro k _ hk
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hk),zero_mul]
  exact fun h => (h (Finset.mem_univ i)).elim

end Kasner

end TruthMines.Results.VacuumCurvatureContinuation
