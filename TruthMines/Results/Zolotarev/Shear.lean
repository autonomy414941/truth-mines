module

public import TruthMines.Results.Zolotarev.Aperture
public import TruthMines.Results.Zolotarev.Faces

/-!
# Shearing parallel layers onto prescribed hyperplanes
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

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

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d k : ℕ} [NeZero d] {R h m : ℝ} {v : Space d}

def width (d k : ℕ) := (2+√d) * extent k + 1

lemma width_pos (d k : ℕ) : 0 < width d k := by
  have := extent_pos k
  unfold width
  positivity

structure Normal (v : Space d) : Prop where
  head : coord v = 1
  bound : ‖v‖ ≤ √d

def shear (v : Space d) (R : ℝ) (x : Space d) :=
  x - along d (⟪x,v⟫ - coord x + R)

@[fun_prop] lemma shear_cont (v : Space d) (R : ℝ) : Continuous (shear v R) := by
  unfold shear along
  fun_prop

lemma Normal.height (hv : Normal v) (R : ℝ) (x : Space d) :
    ⟪shear v R x,v⟫ = coord x - R := by
  rw [shear,along,inner_sub_left,real_inner_smul_left]
  rw [show ⟪e0 d,v⟫ = 1 from hv.head]
  ring

lemma Normal.size (hv : Normal v) (hR : 0 < R) {x : Space d}
    (hx : ‖x‖ ≤ extent k * R) : ‖shear v R x‖ ≤ width d k * R := by
  have hc := coord_lip x 0
  simp only [coord_zero,sub_zero,dist_zero_right] at hc
  refine (norm_sub_le ..).trans ?_
  rw [norm_axis]
  have hi := (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_left hv.bound (norm_nonneg _))
  have ht := abs_add_le (⟪x,v⟫ - coord x) R
  rw [abs_of_pos hR] at ht
  unfold width
  nlinarith [abs_sub ⟪x,v⟫ (coord x),mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg d)]

def transpose (v θ : Space d) := θ - coord θ • (v - e0 d)

lemma Normal.transpose_coord (hv : Normal v) (θ : Space d) :
    coord (transpose v θ) = coord θ := by
  have hh := hv.head
  simp only [transpose,coord,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_e0] at hh ⊢
  rw [hh]
  ring

lemma pairing (v θ : Space d) (R : ℝ) (x : Space d) :
    ⟪shear v R x,θ⟫ = ⟪x,transpose v θ⟫ - R * coord θ := by
  simp only [shear,along,transpose,coord,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x (e0 d)]
  ring

def sight (m : ℝ) (θ : Space d) := m • ((coord θ)⁻¹ • θ)

lemma Normal.separation (hv : Normal v) (m h : ℝ) (θ : Space d) :
    coord (transpose v θ) = 0 ∨ ∀ z, ⟪lateral (m*h) z,transpose v θ⟫ =
      h * coord (transpose v θ) * ⟪z,sight m θ - m • v⟫ := by
  rw [hv.transpose_coord]
  by_cases ha : coord θ = 0
  · exact Or.inl ha
  right
  intro z
  rw [lateral,real_inner_smul_left,inner_sub_left,along,real_inner_smul_left,
    show ⟪e0 d,transpose v θ⟫ = coord θ from hv.transpose_coord θ]
  have he : ⟪z,e0 d⟫ = coord z := real_inner_comm ..
  rw [transpose,inner_sub_right,real_inner_smul_right,inner_sub_right,he,sight,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right]
  field_simp
  ring

end Plates

end TruthMines.Zolotarev
