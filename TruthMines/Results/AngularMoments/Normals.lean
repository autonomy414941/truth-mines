module

public import TruthMines.Results.AngularMoments.Parity

/-!
# Normals parametrized by a short planar arc
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open Finset
open scoped ContDiff

namespace Fan

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.SlicingSharpness
open TruthMines.Core.Analysis.RadialDecay
open TruthMines.Core.Probability.ProbabilityMixtures

variable {d n i j k M : ℕ} [NeZero d] {h t s c : ℝ}

structure Frame (d : ℕ) [NeZero d] where
  w : Space d
  unit : ‖w‖ = 1
  perp : ⟪e0 d,w⟫ = 0

def frame (hd : 1 < d) : Frame d where
  w := EuclideanSpace.single (⟨1,hd⟩ : Fin d) 1
  unit := by simp
  perp := by simp [e0,EuclideanSpace.inner_single_left,Fin.ext_iff]

namespace Frame

variable (f : Frame d)

def node (t : ℝ) := e0 d + t • f.w

lemma coord_node (t : ℝ) : ⟪e0 d,f.node t⟫ = 1 := by
  simp [node,inner_add_right,real_inner_smul_right,f.perp,norm_e0]

lemma node_lower (t : ℝ) : 1 ≤ ‖f.node t‖ := by
  simpa only [coord_node,abs_one,norm_e0,one_mul] using
    abs_real_inner_le_norm (e0 d) (f.node t)

lemma node_pos (t : ℝ) : 0 < ‖f.node t‖ := zero_lt_one.trans_le (f.node_lower t)

lemma node_upper (ht : t ∈ Icc (0:ℝ) 1) : ‖f.node t‖ ≤ 2 := by
  refine (norm_add_le ..).trans ?_
  rw [norm_e0,norm_smul,f.unit,Real.norm_of_nonneg ht.1]
  linarith [ht.2]

lemma node_dist (t s : ℝ) : ‖f.node t - f.node s‖ = |t-s| := by
  rw [node,node,add_sub_add_left_eq_sub,← sub_smul,norm_smul,f.unit,Real.norm_eq_abs,mul_one]

lemma rotatable (t : ℝ) :
    ∃ g : Orth d, f.node t = ‖f.node t‖ • back g (e0 d) := by
  have he : ‖‖f.node t‖⁻¹ • f.node t‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (f.node_pos t).ne']
  obtain ⟨g,hg⟩ := exists_orth_apply_eq (norm_e0 d) he
  refine ⟨g,?_⟩
  change back g (e0 d) = _ at hg
  rw [hg,smul_inv_smul₀ (f.node_pos t).ne']

def rotation (t : ℝ) := (f.rotatable t).choose

lemma rotate_node (t : ℝ) :
    f.node t = ‖f.node t‖ • back (f.rotation t) (e0 d) :=
  (f.rotatable t).choose_spec

lemma dot_node (t : ℝ) (x : Space d) :
    ⟪f.node t,back (f.rotation t) x⟫ = ‖f.node t‖ * coord x := by
  conv_lhs => rw [f.rotate_node t,real_inner_smul_left,LinearIsometryEquiv.inner_map_map]
  rfl

end Frame

end Fan

end TruthMines.AngularMoments
