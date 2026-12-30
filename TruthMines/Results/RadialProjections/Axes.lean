module

public import TruthMines.Results.RadialProjections.Mask

/-!
# The two distinguished axes and the transverse subspace
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n m k p : ℕ} {x y θ : Space (n+2)} {h s L : ℝ}

def pole (n : ℕ) : Space (n+2) := EuclideanSpace.single (0 : Fin (n+1)).succ 1

def level (x : Space (n+2)) := ⟪pole n,x⟫

lemma axial (x : Space (n+2)) : coord x = x 0 := by
  simp [coord,e0,EuclideanSpace.inner_single_left]

lemma equatorial (x : Space (n+2)) : level x = x (0 : Fin (n+1)).succ := by
  simp [level,pole,EuclideanSpace.inner_single_left]

@[fun_prop] lemma level_cont : Continuous (level (n := n)) := by unfold level; fun_prop

@[simp] lemma pole_norm (n : ℕ) : ‖pole n‖ = 1 := by simp [pole]
@[simp] lemma pole_coord (n : ℕ) : coord (pole n) = 0 := by simp [axial,pole]
@[simp] lemma pole_level (n : ℕ) : level (pole n) = 1 := by simp [level]
@[simp] lemma level_e0 (n : ℕ) : level (e0 (n+2)) = 0 := by simp [equatorial,e0]
@[simp] lemma coord_e0 (n : ℕ) : coord (e0 (n+2)) = 1 := by simp [coord,norm_e0]

lemma coord_abs (x : Space (n+2)) : |coord x| ≤ ‖x‖ := by
  simpa only [coord_zero,sub_zero,dist_zero_right] using coord_lip x 0

lemma level_abs (x : Space (n+2)) : |level x| ≤ ‖x‖ := by
  simpa [level] using abs_real_inner_le_norm (pole n) x

lemma level_lip (x y : Space (n+2)) : |level x - level y| ≤ dist x y := by
  rw [dist_eq_norm,level,level,← inner_sub_right]
  exact level_abs _

lemma coord_sub (x y : Space (n+2)) : coord (x-y) = coord x - coord y := inner_sub_right ..
lemma coord_scale (r : ℝ) (x : Space (n+2)) : coord (r • x) = r * coord x := real_inner_smul_right ..
lemma level_add (x y : Space (n+2)) : level (x+y) = level x + level y := inner_add_right ..
lemma level_sub (x y : Space (n+2)) : level (x-y) = level x - level y := inner_sub_right ..
lemma level_scale (r : ℝ) (x : Space (n+2)) : level (r • x) = r * level x := real_inner_smul_right ..

def rest (x : Space (n+2)) := x - coord x • e0 (n+2) - level x • pole n

@[fun_prop] lemma rest_cont : Continuous (rest (n := n)) := by unfold rest; fun_prop

@[simp] lemma rest_coord (x : Space (n+2)) : coord (rest x) = 0 := by
  simp [rest,coord_sub,coord_scale]
@[simp] lemma rest_level (x : Space (n+2)) : level (rest x) = 0 := by
  simp [rest,level_sub,level_scale]

lemma rest_apply (x : Space (n+2)) (i : Fin n) : rest x i.succ.succ = x i.succ.succ := by
  have he : i.succ.succ ≠ 1 := by intro hf; have := congrArg Fin.val hf; simp at this
  simp [rest,e0,pole,he]

lemma rest_norm (x : Space (n+2)) : ‖rest x‖ ≤ 3 * ‖x‖ := by
  refine (norm_sub_le ..).trans ((add_le_add_left (norm_sub_le ..) _).trans ?_)
  rw [norm_smul,norm_smul,norm_e0,pole_norm,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [level_abs x,coord_abs x]

lemma rest_self (x y : Space (n+2)) : ⟪rest x,y⟫ = ⟪x,rest y⟫ := by
  simp only [rest,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    coord,level,real_inner_comm x (pole _),real_inner_comm x (e0 _)]
  ring

end TruthMines.RadialProjections
