module

public import TruthMines.Results.AngularMoments.Normals

/-!
# Translated arrays of alternating layers with a common separation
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

def pitch (k : ℕ) := extent k + 2*((k:ℝ)+1) + 4

def shrink (k : ℕ) := (pitch k + extent k)⁻¹

lemma pitch_pos (k : ℕ) : 0 < pitch k := by
  have := extent_pos k
  unfold pitch
  positivity

lemma shrink_pos (k : ℕ) : 0 < shrink k :=
  inv_pos.mpr (add_pos (pitch_pos k) (extent_pos k))

lemma shrink_le (k : ℕ) : shrink k ≤ 1 := by
  rw [shrink,inv_le_one_iff₀]
  right
  unfold pitch extent
  linarith [Nat.cast_nonneg (α := ℝ) k]

namespace Frame

variable (f : Frame d) {x y : Space d}

def tray (k : ℕ) (t : ℝ) (x : Space d) :=
  back (f.rotation t) x + (pitch k * t) • e0 d

lemma tray_size (ht : t ∈ Icc (0:ℝ) 1) (hx : ‖x‖ ≤ extent k) :
    ‖f.tray k t x‖ ≤ pitch k + extent k := by
  refine (norm_add_le ..).trans ?_
  rw [LinearIsometryEquiv.norm_map,norm_smul,norm_e0,
    Real.norm_of_nonneg (mul_nonneg (pitch_pos k).le ht.1)]
  linarith [mul_le_of_le_one_right (pitch_pos k).le ht.2]

lemma tray_lower (t : ℝ) {b : Bool} (hh : 0 < h)
    (hx : onLayer h k b x) :
    ‖f.node t‖ + pitch k * t ≤ ⟪f.node t,f.tray k t x⟫ := by
  obtain ⟨i,_,_,he⟩ := hx
  rw [tray,inner_add_right,f.dot_node,real_inner_smul_right,
    real_inner_comm (e0 d) _,f.coord_node,he,mul_one]
  apply add_le_add_left
  exact le_mul_of_one_le_right (norm_nonneg _) (by simp; positivity)

lemma tray_upper (hs : s ∈ Icc (0:ℝ) 1) {b : Bool} (hh : 0 < h)
    (hy : onLayer h k b y) (hu : ‖y‖ ≤ extent k) (hl : s ≤ t) :
    ⟪f.node t,f.tray k s y⟫ ≤ ‖f.node t‖ + pitch k*s +
      2*((k:ℝ)+1)*h + (t-s)*(extent k+1) := by
  obtain ⟨i,hi,_,he⟩ := hy
  have hv := (abs_real_inner_le_norm (f.node t-f.node s) (back (f.rotation s) y)).trans
    (mul_le_mul_of_nonneg_left (le_trans (LinearIsometryEquiv.norm_map ..).le hu)
      (norm_nonneg _))
  rw [inner_sub_left,f.dot_node,f.node_dist,abs_of_nonneg (sub_nonneg.mpr hl),he] at hv
  have hn := norm_sub_norm_le (f.node s) (f.node t)
  rw [f.node_dist,abs_of_nonpos (sub_nonpos.mpr hl)] at hn
  have hi' : (i:ℝ) ≤ k+1 := by exact_mod_cast hi
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul (f.node_upper hs) hi'
    (by positivity) (by norm_num)) hh.le
  rw [tray,inner_add_right,real_inner_smul_right,real_inner_comm (e0 d) _,f.coord_node]
  linarith [(abs_le.mp hv).2,hc]

lemma tray_gap (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    {b b' : Bool} (hh : 0 < h) (hl : h ≤ t-s) (hx : onLayer h k b x)
    (hy : onLayer h k b' y) (hu : ‖y‖ ≤ extent k) :
    h ≤ dist (f.tray k t x) (f.tray k s y) := by
  have hv := (abs_real_inner_le_norm (f.node t) (f.tray k t x - f.tray k s y)).trans
    (mul_le_mul_of_nonneg_right (f.node_upper ht) (norm_nonneg _))
  rw [inner_sub_right,← dist_eq_norm] at hv
  have h₁ := f.tray_lower t hh hx
  have h₂ := f.tray_upper hs hh hy hu (sub_nonneg.mp (hh.le.trans hl))
  unfold pitch at h₁ h₂
  linarith [(abs_le.mp hv).2,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]

end Frame

end Fan

end TruthMines.AngularMoments
