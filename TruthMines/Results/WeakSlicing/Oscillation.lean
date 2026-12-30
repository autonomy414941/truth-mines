module

public import TruthMines.Results.WeakSlicing.Mask

/-!
# A uniform bound on the oscillation of masked increments
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open TruthMines.Core.Analysis.TransportDual EvenSlicing.Slice

variable {d m : ℕ} {P : Gauge} (E : Envelope d m P)

def increment (N i : ℕ) (x z : Space d) :=
  (E.mid x - E.mid (x+z)) * mask E N i (x+z)

def rate (P : Gauge) (i : ℕ) := (272^P.p + 2) * slope P i

lemma rate_pos (P : Gauge) (i : ℕ) : 0 < rate P i :=
  mul_pos (by positivity) (slope_pos ..)

private lemma at_base {N i : ℕ} {x z : Space d} (hz : ‖z‖ ≤ width i)
    (h : mask E N i (x+z) ≠ 0) :
    |E.mid x - E.mid (x+z)| ≤ slope P i * width i := by
  have he : dist x (x+z) ≤ width i := by rw [add_dist]; exact hz
  exact (small_change E (mask_shift E h hz).2 he).trans
    (mul_le_mul_of_nonneg_left he (slope_pos ..).le)

lemma increment_size (N : ℕ) (x : Space d) {i : ℕ} {z : Space d} (hz : ‖z‖ ≤ width i) :
    |increment E N i x z| ≤ slope P i * width i := by
  rw [increment,abs_mul]
  by_cases h : mask E N i (x+z) = 0
  · rw [h,abs_zero,mul_zero]
    exact mul_nonneg (slope_pos ..).le (width_pos _).le
  exact (mul_le_of_le_one_right (abs_nonneg _) (mask_bound ..)).trans (at_base E hz h)

private lemma near_change {N i : ℕ} {x y z : Space d} (hz : ‖z‖ ≤ width i)
    (hxy : dist x y ≤ width i) (h : mask E N i (x+z) ≠ 0) :
    |increment E N i x z - increment E N i y z| ≤ rate P i * dist x y := by
  obtain ⟨hu,hv⟩ := mask_shift E h hz
  have ha := at_base E hz h
  have hb := small_change E hv hxy
  have hc := small_change E hu (show dist (x+z) (y+z) ≤ width i by rwa [dist_add_right])
  have hd := mask_change E N i (x+z) (y+z)
  rw [dist_add_right] at hc hd
  have ad := mul_le_mul_of_nonneg_left hd (slope_pos P i).le
  rw [increment,increment,
    show ∀ a b c e : ℝ, a*b-c*e = a*(b-e)+(a-c)*e by intros;ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul, sub_sub_sub_comm]
  have hs := (abs_sub _ _).trans (add_le_add hb hc)
  refine (add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul hs (mask_bound ..) (abs_nonneg _) (by
      have := slope_pos P i; positivity))).trans ?_
  unfold rate
  linarith

theorem increment_lip (N : ℕ) (x y : Space d) {i : ℕ} {z : Space d} (hz : ‖z‖ ≤ width i) :
    |increment E N i x z - increment E N i y z| ≤ rate P i * dist x y := by
  have he := slope_pos P i
  rcases le_total (dist x y) (width i) with h|h
  · by_cases hx : mask E N i (x+z) = 0
    · by_cases hy : mask E N i (y+z) = 0
      · simp only [increment,hx,hy,mul_zero,sub_zero,abs_zero]
        exact mul_nonneg (rate_pos ..).le dist_nonneg
      rw [abs_sub_comm,dist_comm]
      exact near_change E hz (by rwa [dist_comm]) hy
    exact near_change E hz h hx
  refine ((abs_sub _ _).trans (add_le_add (increment_size E N x hz) (increment_size E N y hz))).trans ?_
  unfold rate
  linarith [mul_le_mul_of_nonneg_left h he.le,
    show 0 ≤ 272^P.p * slope P i * dist x y by positivity]

end TruthMines.WeakSlicing
