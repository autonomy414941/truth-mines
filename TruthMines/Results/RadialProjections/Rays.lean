module

public import TruthMines.Results.RadialProjections.Centers

/-!
# Anisotropic stacks through a projective chart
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

def raw (i : Index n m) (h : ℝ) (x : Space (n+2)) :=
  (1 + h * m^2 * level x) • spine i + (h * m) • rest x + coord x • e0 (n+2)

def patch (i : Index n m) (h : ℝ) (x : Space (n+2)) := shear (normal i) 1 (raw i h x)

@[fun_prop] lemma patch_cont (i : Index n m) (h : ℝ) : Continuous (patch i h) := by
  unfold patch raw
  fun_prop

lemma raw_coord (i : Index n m) (h : ℝ) (x : Space (n+2)) : coord (raw i h x) = coord x := by
  simp [raw,coord_add,coord_scale]

lemma patch_height (i : Index n m) (h : ℝ) (x : Space (n+2)) :
    ⟪patch i h x,normal i⟫ = coord x - 1 := by
  rw [patch,(is_normal i).height,raw_coord]

lemma patch_level (i : Index n m) (h : ℝ) (x : Space (n+2)) :
    level (patch i h x) = 1 + h * m^2 * level x := by
  simp [patch,shear,raw,along,level_sub,level_add,level_scale]

lemma patch_tail (i : Index n m) (h : ℝ) (x : Space (n+2)) (l : Fin n) :
    patch i h x l.succ.succ = level (patch i h x) * ((i.2 l).val / (m:ℝ)) +
      (h*m) * x l.succ.succ := by
  rw [patch_level]
  simp [patch,shear,raw,along,e0,rest_apply,spine_tail]

def view (i : Index n m) (h : ℝ) (θ : Space (n+2)) :=
  coord θ • e0 (n+2) + h • angle i θ

@[simp] lemma view_coord (i : Index n m) (h : ℝ) (θ : Space (n+2)) :
    coord (view i h θ) = coord θ := by simp [view,coord_add,coord_scale]

lemma observation (i : Index n m) (h : ℝ) (θ x : Space (n+2)) :
    ⟪patch i h x,θ⟫ = ⟪x,view i h θ⟫ + (center i θ - coord θ) := by
  have he : ⟪e0 (n+2),transpose (normal i) θ⟫ = coord θ := (is_normal i).transpose_coord θ
  have h₀ : ⟪x,e0 (n+2)⟫ = coord x := real_inner_comm ..
  have h₁ : ⟪x,pole n⟫ = level x := real_inner_comm ..
  rw [patch,pairing,raw,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,he,rest_self,view,angle,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,h₀,h₁,center]
  ring

lemma response_focus (ha : coord θ ≠ 0) (i : Index n m) (h : ℝ) (x : Space (n+2)) :
    ⟪lateral 1 x,view i h θ⟫ = h * coord (view i h θ) * ⟪x,focus i θ⟫ := by
  rw [view_coord,lateral,one_smul,inner_sub_left,along,real_inner_smul_left,
    show ⟪e0 (n+2),view i h θ⟫ = coord θ from view_coord ..,view,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,show ⟪x,e0 (n+2)⟫ = coord x from real_inner_comm ..,
    focus,real_inner_smul_right]
  field_simp
  ring

end TruthMines.RadialProjections
