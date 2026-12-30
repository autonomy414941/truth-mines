module

public import TruthMines.Results.RadialProjections.Grid

/-!
# The rescaled normal coordinates separate every pair of labels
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

variable {n m k p : ℕ} {x y θ : Space (n+2)} {h s L : ℝ} {i j : Index n m}

def center (i : Index n m) (θ : Space (n+2)) := ⟪spine i,transpose (normal i) θ⟫

def angle (i : Index n m) (θ : Space (n+2)) :=
  ((m:ℝ)^2 * center i θ) • pole n + (m:ℝ) • rest (transpose (normal i) θ)

def focus (i : Index n m) (θ : Space (n+2)) := (coord θ)⁻¹ • angle i θ

@[simp] lemma angle_level (i : Index n m) (θ : Space (n+2)) :
    level (angle i θ) = (m:ℝ)^2 * center i θ := by
  simp [angle,level_add,level_scale]

@[simp] lemma angle_coord (i : Index n m) (θ : Space (n+2)) :
    coord (angle i θ) = 0 := by
  simp [angle,coord_add,coord_scale]

lemma pole_succ (l : Fin n) : pole n l.succ.succ = 0 := by
  have hn : l.succ.succ ≠ 1 := by intro hf; have := congrArg Fin.val hf; simp at this
  simp [pole,hn]

lemma angle_tail (i : Index n m) (θ : Space (n+2)) (l : Fin n) :
    angle i θ l.succ.succ = m * (θ l.succ.succ - coord θ * ((i.2 l).val / (m:ℝ))) := by
  simp only [angle,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,rest_apply,transpose,
    PiLp.sub_apply,normal_tail,pole_succ,mul_zero,zero_add]
  have hn : l.succ.succ ≠ 0 := by simp
  simp [e0,hn]

lemma difference_center (he : i.2 = j.2) (θ : Space (n+2)) :
    center i θ - center j θ = -coord θ * (slope i - slope j) := by
  have hh : ⟪spine j,pole n⟫ = 1 := (real_inner_comm ..).trans (spine_level j)
  have heq : ⟪spine j,normal i - normal j⟫ = slope i - slope j := by
    rw [normal_difference he,real_inner_smul_right,hh,mul_one]
  rw [inner_sub_right] at heq
  simp only [center,same_spine he,transpose,inner_sub_right,real_inner_smul_right]
  linear_combination -coord θ * heq

lemma integer_gap {u v : Fin m} (hn : u ≠ v) : 1 ≤ |(v.val:ℝ) - u.val| := by
  rcases lt_or_gt_of_ne hn with h|h
  · have hh : (u.val:ℝ) + 1 ≤ v.val := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith) (le_abs_self _)
  have hh : (v.val:ℝ) + 1 ≤ u.val := by exact_mod_cast Nat.succ_le_of_lt h
  exact le_trans (by linarith) (neg_le_abs _)

lemma focus_separated (ha : coord θ ≠ 0) (i j : Index n m) (hn : i ≠ j) :
    1 ≤ dist (focus i θ) (focus j θ) := by
  have hm : 0 < (m:ℝ) := by
    have := i.1.isLt
    exact_mod_cast (show 0 < m by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at this)
  by_cases he : i.2 = j.2
  · have hi : i.1 ≠ j.1 := fun h => hn (Prod.ext h he)
    refine le_trans ?_ (level_lip ..)
    rw [focus,focus,level_scale,level_scale,angle_level,angle_level,
      ← mul_sub,← mul_sub,difference_center he,slope,slope]
    convert integer_gap hi using 2
    field_simp
    ring
  obtain ⟨l,hl⟩ := Function.ne_iff.mp he
  rw [dist_eq_norm]
  refine le_trans ?_ (PiLp.norm_apply_le _ l.succ.succ)
  simp only [focus,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,angle_tail,Real.norm_eq_abs]
  convert integer_gap hl using 2
  field_simp
  ring

end TruthMines.RadialProjections
