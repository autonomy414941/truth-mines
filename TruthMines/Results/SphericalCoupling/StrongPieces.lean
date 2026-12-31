module

public import TruthMines.Results.SphericalCoupling.Recovery
public import TruthMines.Results.WeakSlicing.Rate

/-!
# Lipschitz estimates for the localized partition
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.EvenSlicing.Slice TruthMines.WeakSlicing

namespace EvenCase

variable {d j : ℕ} [NeZero d] (A : Slice d j) (E : Envelope d (2*j))

lemma stable : Stable A.averages := by
  intro i f L hf x y
  apply A.smooth_deviation (scale_pos _)
  intro z _
  simpa only [dist_add_right] using hf (x+z) (y+z)

omit [NeZero d] in
private lemma gate_change (N i : ℕ) {r : ℝ} (hi : r ≤ scale i)
    (x y : Space d) :
    |gate E N i x - gate E N i y| * r ≤ 272^(2*j+1) * dist x y / 256 := by
  unfold gate
  split
  · have e := E.cut_lip (mul_pos (by norm_num : (0:ℝ) < 256) (scale_pos i)) x y
    change |_ - _| * _ ≤ 272^(2*j+1) * dist x y at e
    linarith [mul_le_mul_of_nonneg_left hi
      (abs_nonneg (E.cut (256 * scale i) x - E.cut (256 * scale i) y))]
  · rw [ContinuousMap.one_apply,ContinuousMap.one_apply,sub_self,abs_zero,zero_mul]
    positivity

private lemma gate_lip (N i k : ℕ) {r : ℝ} (hr : 0 < r) (hi : r ≤ scale i)
    (x y : Space d) :
    |A.smooth (scale k) (restrictedGate A.averages E N i) x -
      A.smooth (scale k) (restrictedGate A.averages E N i) y| * r ≤
      272^(2*j+1) * dist x y := by
  apply (le_div_iff₀ hr).mp
  apply A.smooth_deviation (scale_pos _)
  intro z _
  apply (le_div_iff₀ hr).mpr
  rw [← dist_add_right x y z]
  generalize x + z = u, y + z = v
  have hv := veil_bounds A.averages N i u
  have hg := gate_values E N i v
  have ha := veil_lip A.averages (stable A) N i u v
  have hb := gate_change E N i hi u v
  rw [restrictedGate,ContinuousMap.mul_apply,ContinuousMap.mul_apply,
    show ∀ a b c e : ℝ, a*b-c*e = a*(b-e)+(a-c)*e by intros;ring]
  refine (mul_le_mul_of_nonneg_right (abs_add_le ..) hr.le).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hv.1,abs_of_nonneg hg.1]
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_of_le_one_left (abs_nonneg _) hv.2)
    ((mul_le_of_le_one_right (abs_nonneg _) hg.2).trans ha)) hr.le).trans ?_
  have h := mul_le_mul_of_nonneg_left (hi.trans (scale_unit i))
    (dist_nonneg (x := u) (y := v))
  have hc : (272:ℝ) ≤ 272^(2*j+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 272)
      (by omega : 1 ≤ 2*j+1)
  linarith [dist_nonneg (x := u) (y := v), mul_le_mul_of_nonneg_right hc (dist_nonneg (x := u) (y := v))]

lemma block_lip (N i : ℕ) (x y : Space d) :
    |block A.averages E N i x - block A.averages E N i y| * scale (i+1) ≤
      544^(2*j+1) * dist x y := by
  have a := gate_lip A E N (i+1) (i+2) (scale_pos (i+1)) le_rfl x y
  have b := gate_lip A E N i i (scale_pos (i+1)) (scale_anti (by omega)) x y
  have t := mul_le_mul_of_nonneg_right (twice_pow 272 (by norm_num) (2*j))
    (dist_nonneg (x := x) (y := y))
  norm_num at t
  rw [block, ContinuousMap.sub_apply, ContinuousMap.sub_apply, sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (scale_pos _).le).trans ?_
  rw [add_mul]
  change |A.smooth _ _ x - A.smooth _ _ y| * _ + |A.smooth _ _ x - A.smooth _ _ y| * _ ≤ _
  linarith

end EvenCase

end TruthMines.SphericalCoupling
