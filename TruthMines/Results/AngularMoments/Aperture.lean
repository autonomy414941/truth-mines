module

public import TruthMines.Results.AngularMoments.Angles
public import TruthMines.Results.Zolotarev.ApertureSum

/-!
# The angular profiles of a fan have bounded overlap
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
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.MixedSlicing
open scoped ContDiff

namespace Fan

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.SlicingSharpness
open TruthMines.Core.Analysis.RadialDecay
open TruthMines.Core.Probability.ProbabilityMixtures

variable {d n i j k M : ℕ} [NeZero d] {h t s c : ℝ}

open TruthMines.Zolotarev.Plates (separated_total quota quota_pos)

namespace Frame

variable (f : Frame d)

def angle (g : Orth d) (t : ℝ) :=
  SlicingSharpness.tilt (fiber d) (g * f.rotation t)

lemma angle_nn (g : Orth d) (t : ℝ) : 0 ≤ f.angle g t := norm_nonneg _

lemma cross (t s : ℝ) : ⟪f.node t,f.w - s • e0 d⟫ = t-s := by
  rw [inner_sub_right,real_inner_smul_right,real_inner_comm (e0 d) _,f.coord_node]
  simp [node,inner_add_left,real_inner_smul_left,f.perp,f.unit]

lemma angle_gap (g : Orth d) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    |t-s| ≤ 4 * (f.angle g t + f.angle g s) := by
  let v := f.w - s • e0 d
  have hn : ‖v‖ ≤ 2 := by
    refine (norm_sub_le ..).trans ?_
    rw [f.unit,norm_smul,norm_e0,Real.norm_of_nonneg hs.1]
    linarith [hs.2]
  have hv : ⟪back (f.rotation s) (e0 d),v⟫ = 0 := by
    have he := f.cross s s
    rw [sub_self,f.rotate_node s,real_inner_smul_left] at he
    exact (mul_eq_zero.mp he).resolve_left (f.node_pos s).ne'
  have hu (z : ℝ) : ‖back (f.rotation z) (e0 d)‖ = 1 := by simp [norm_e0]
  have he := miss_pair (hu t) (MixedSlicing.axis_norm g) (hu s) hv
  rw [← rotated_miss,← rotated_miss] at he
  rw [← f.cross t s,f.rotate_node t,real_inner_smul_left,abs_mul,abs_norm]
  refine (mul_le_mul (f.node_upper ht) he (abs_nonneg _) (by norm_num)).trans ?_
  change 2 * ((f.angle g t + f.angle g s) * ‖v‖) ≤ _
  linarith [mul_le_mul_of_nonneg_left hn (add_nonneg (f.angle_nn g t) (f.angle_nn g s))]

end Frame

lemma cap_compare {p : Space 1} (hk : 0 < k) (hx : ‖p‖ ≤ 8*(s/h)) :
    cap k h s ≤ 128 * decay 0 p := by
  have he : (1+‖p‖)^2 ≤ 128 * (1+(s/h)^2) := by
    have ht := pow_le_pow_left₀ (norm_nonneg _) hx 2
    nlinarith [sq_nonneg (1-‖p‖)]
  have hm : 1 + (s/h)^2 ≤ (1 + (s/h)^2)^k := by
    simpa using pow_le_pow_right₀ (show 1 ≤ 1 + (s/h)^2 by simp [sq_nonneg])
      (show 1 ≤ k from hk)
  rw [Core.Analysis.RadialDecay.cap,decay,Real.rpow_neg (by positivity),← div_eq_mul_inv]
  norm_num
  rw [← one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def offset (i j : Fin M) := ((i.val:ℝ)-j.val) • e0 1

lemma offset_norm (i j : Fin M) : ‖offset i j‖ = |(i.val:ℝ)-j.val| := by
  simp [offset,norm_smul,norm_e0]

lemma offset_total (j : Fin M) :
    ∑ i, decay 0 (offset i j) ≤ quota 1 := by
  apply separated_total
  intro i l hn
  rw [dist_eq_norm,offset,offset,← sub_smul,norm_smul,norm_e0,Real.norm_eq_abs,mul_one,
    sub_sub_sub_cancel_right]
  simpa only [mul_one] using steps zero_lt_one (show i.val ≠ l.val from fun he => hn (Fin.ext he))

lemma Frame.overlap (f : Frame d) (g : Orth d) (hk : 0 < k)
    (hh : 0 < h) [NeZero M] (hu : ∀ i : Fin M, (i.val:ℝ)*h ≤ 1) :
    (∑ i : Fin M, cap k h (f.angle g (i.val*h))) ≤ 128 * quota 1 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin M))
    (fun i => f.angle g (i.val*h)) Finset.univ_nonempty
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (offset_total j) (by norm_num : (0:ℝ) ≤ 128))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => cap_compare hk ?_
  have hi := f.angle_gap g (show (i.val:ℝ)*h ∈ Icc (0:ℝ) 1 from ⟨by positivity,hu i⟩)
    (show (j.val:ℝ)*h ∈ Icc (0:ℝ) 1 from ⟨by positivity,hu j⟩)
  rw [← sub_mul,abs_mul,abs_of_pos hh] at hi
  rw [offset_norm,← mul_div_assoc,le_div_iff₀ hh]
  linarith [hj i (mem_univ i)]

end Fan

end TruthMines.AngularMoments
