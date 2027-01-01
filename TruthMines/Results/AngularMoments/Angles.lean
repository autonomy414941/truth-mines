module

public import TruthMines.Results.AngularMoments.Normals
public import TruthMines.Results.MixedSlicing.Distance
public import TruthMines.Results.SphericalSlicing.Split

/-!
# Angle of a line projection to each rotated normal
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing
open scoped ContDiff

namespace Fan

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.SlicingSharpness
open TruthMines.Core.Analysis.RadialDecay
open TruthMines.Core.Probability.ProbabilityMixtures

variable {d n i j k M : ℕ} [NeZero d] {h t s c : ℝ}

def fiber (d : ℕ) [NeZero d] : Submodule ℝ (Space d) := (ℝ ∙ e0 d)ᗮ

lemma fiber_rank (d : ℕ) [NeZero d] : Module.finrank ℝ (fiber d) = d-1 := by
  have he := (ℝ ∙ e0 d).finrank_add_finrank_orthogonal
  have hn : e0 d ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_e0]; simp)
  rw [finrank_span_singleton hn,finrank_euclideanSpace_fin] at he
  exact Nat.eq_sub_of_add_eq' he

lemma along (g : Orth d) (x : Space d) :
    coord (project (fiber d) g x) = coord (back g x) := by
  simp only [project,fiber,Submodule.starProjection_orthogonal_val,sub_sub_cancel,
    Submodule.starProjection_unit_singleton ℝ (norm_e0 d)]
  exact coord_axis _

lemma turn_inner (g u : Orth d) (x : Space d) :
    coord (back (g*u) x) = ⟪back u x,MixedSlicing.axis g⟫ := by
  rw [coord,real_inner_comm,← (back g).inner_map_map (back u x) (MixedSlicing.axis g),
    MixedSlicing.axis,back_turn]
  simp only [back,orthToLinearIsometryEquiv_apply,orthApply_mul]

def miss (x y : Space d) := ‖y - ⟪x,y⟫ • x‖

omit [NeZero d] in
lemma miss_swap {x y : Space d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    miss x y = miss y x := by
  have he : miss x y ^ 2 = miss y x ^ 2 := by
    rw [miss,miss,SphericalSlicing.residual_sq hx,SphericalSlicing.residual_sq hy,
      hx,hy,real_inner_comm]
  unfold miss at *
  nlinarith [norm_nonneg (y - ⟪x,y⟫ • x),norm_nonneg (x - ⟪y,x⟫ • y)]

lemma rotated_miss (g u : Orth d) :
    SlicingSharpness.tilt (fiber d) (g*u) = miss (MixedSlicing.axis g) (back u (e0 d)) := by
  rw [SlicingSharpness.tilt,fiber,Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ (norm_e0 d),miss,
    ← (back g).norm_map (back u (e0 d) - _),map_sub,map_smul,MixedSlicing.axis,back_turn]
  have hi := turn_inner g u (e0 d)
  rw [coord,real_inner_comm (MixedSlicing.axis g) _] at hi
  rw [hi,MixedSlicing.axis]
  simp only [turn,back,orthToLinearIsometryEquiv_apply,orthApply_mul]

omit [NeZero d] in
lemma miss_pair {x y z v : Space d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hv : ⟪z,v⟫ = 0) : |⟪x,v⟫| ≤ (miss y x + miss y z) * ‖v‖ := by
  have h₁ := abs_real_inner_le_norm (x - ⟪y,x⟫ • y) v
  have h₂ := abs_real_inner_le_norm (y - ⟪z,y⟫ • z) v
  rw [inner_sub_left,real_inner_smul_left] at h₁ h₂
  rw [hv,mul_zero,sub_zero] at h₂
  have h₃ : |⟪y,x⟫| ≤ 1 := by simpa [hy,hx] using abs_real_inner_le_norm y x
  rw [add_mul,miss_swap hy hz]
  calc
    _ ≤ |⟪x,v⟫ - ⟪y,x⟫ * ⟪y,v⟫| + |⟪y,x⟫ * ⟪y,v⟫| :=
      by simpa only [sub_add_cancel] using abs_add_le (⟪x,v⟫ - ⟪y,x⟫ * ⟪y,v⟫) (⟪y,x⟫ * ⟪y,v⟫)
    _ ≤ _ := add_le_add h₁ (by rw [abs_mul]
                               exact (mul_le_of_le_one_left (abs_nonneg _) h₃).trans h₂)

end Fan

end TruthMines.AngularMoments
