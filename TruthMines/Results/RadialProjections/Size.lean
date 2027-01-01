module

public import TruthMines.Results.RadialProjections.Field

/-!
# Uniform size of the affine patches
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
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n m k p : ℕ} {x y θ : Space (n+2)} {h s L : ℝ} {i j : Index n m}

def box (d k : ℕ) := 2 * √d + 4 * extent k

def size (d k : ℕ) := (2+√d) * box d k + 1

lemma size_pos (d k : ℕ) : 0 < size d k := by
  have := extent_pos k
  unfold size box
  positivity

lemma Spacing.step_bound (hs : Spacing k m h) : h*m^2 ≤ 1/64 := by
  have hh := hs.pos
  have he : 1 ≤ extent k := by unfold extent; linarith [(Nat.cast_nonneg (α := ℝ) k)]
  exact (le_mul_of_one_le_right (by positivity) he).trans_eq hs.budget

lemma Spacing.narrow (hs : Spacing k m h) : h*m ≤ 1/64 := by
  refine le_trans ?_ hs.step_bound
  rw [sq]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hs.order) hs.pos.le

lemma Spacing.short (hs : Spacing k m h) : h*m ≤ 1 := hs.narrow.trans (by norm_num)

lemma Spacing.tiny (hs : Spacing k m h) : h ≤ 1/64 :=
  (le_mul_of_one_le_right hs.pos.le hs.order).trans hs.narrow

lemma Spacing.raw_bound (hs : Spacing k m h) (i : Index n m) (hx : ‖x‖ ≤ extent k) :
    ‖raw i h x‖ ≤ box (n+2) k := by
  have hh := hs.pos
  have hl := hs.sections i hx
  have hb := hl.1
  have hu := hl.2
  rw [patch_level] at hb hu
  refine (norm_add_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans ?_)
  rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    norm_e0,abs_of_nonneg (by linarith : 0 ≤ 1 + h * m^2 * level x),
    abs_of_nonneg (by positivity : 0 ≤ h*m),mul_one]
  refine (add_le_add (add_le_add (mul_le_mul hu (spine_bound i) (norm_nonneg _) (by norm_num))
    (mul_le_of_le_one_left (norm_nonneg _) hs.short)) (coord_abs x)).trans ?_
  unfold box
  linarith [rest_norm x]

lemma Spacing.bound (hs : Spacing k m h) (i : Index n m) (hx : ‖x‖ ≤ extent k) :
    ‖patch i h x‖ ≤ size (n+2) k := by
  have hh := hs.raw_bound i hx
  have hi := (abs_real_inner_le_norm (raw i h x) (normal i)).trans
    (mul_le_mul hh (is_normal i).bound (norm_nonneg _) ((norm_nonneg _).trans hh))
  refine (norm_sub_le ..).trans ?_
  rw [norm_axis]
  have hb := abs_add_le (⟪raw i h x,normal i⟫ - coord (raw i h x)) 1
  rw [abs_one] at hb
  unfold size
  linarith [abs_sub ⟪raw i h x,normal i⟫ (coord (raw i h x)),coord_abs (raw i h x)]

end TruthMines.RadialProjections
