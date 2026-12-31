module

public import TruthMines.Results.AngularMoments.Arrays

/-!
# Affine changes of scalar tests and a bound for one rotated copy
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

def shifted (p : Scalar) (hc : 0 < c) (t : ℝ) : Scalar where
  f x := (p.f (c*(x+t)) - p.f (c*t))/c
  zero := by simp
  lip x y := by
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hc]
    refine (div_le_div_of_nonneg_right (p.lip ..) hc.le).trans ?_
    rw [← mul_sub,add_sub_add_right_eq_sub,abs_mul,abs_of_pos hc,mul_div_cancel_left₀ _ hc.ne']

omit [NeZero d] in
lemma affine_reading {P : Measure (Space d)} [IsProbabilityMeasure P] {R : ℝ}
    (hP : Inside P R) {v : Space d → ℝ} (hv : Continuous v) (p : Scalar) (hc : 0 < c) (t : ℝ) :
    (∫ x, p.f (c*(v x+t)) ∂P) =
      c * (∫ x, (shifted p hc t).f (v x) ∂P) + p.f (c*t) := by
  simp only [shifted,integral_div]
  rw [integral_sub (hP.int (by fun_prop)) (integrable_const _),
      integral_const,probReal_univ,one_smul,mul_div_cancel₀ _ hc.ne',sub_add_cancel]

def readProbe (d : ℕ) [NeZero d] (p : Scalar) : Probe d where
  f x := p.f (coord x)
  zero := by simp [p.zero]
  lip x y := (p.lip ..).trans (coord_lip x y)

namespace Frame

variable (f : Frame d)

def bias (k : ℕ) (g : Orth d) (t : ℝ) := ⟪(pitch k*t) • e0 d,MixedSlicing.axis g⟫

lemma sample_reading (g : Orth d) (t h : ℝ) (k : ℕ) (b : Bool) (p : Scalar) :
    (∫ x, p.f ⟪x,MixedSlicing.axis g⟫ ∂f.sample k h t b) =
      shrink k * readout (fiber d)
        (readProbe d (shifted p (shrink_pos k) (bias k g t)))
        (g * f.rotation t) (band d 1 h k b) 0 +
      p.f (shrink k*bias k g t) := by
  rw [sample,integral_map (f.place_cont ..).aemeasurable (by fun_prop)]
  simp only [readout,readProbe,add_zero,along,turn_inner,place,tray,real_inner_smul_left,
    inner_add_left,bias]
  exact affine_reading (band_inside ..) (by fun_prop) p (shrink_pos k) _

lemma sample_bound (g : Orth d) (t : ℝ) (hh : 0 < h) (n : ℕ) (p : Scalar) :
    |gap (f.sample (2*n) h t true) (f.sample (2*n) h t false)
      (fun x => p.f ⟪x,MixedSlicing.axis g⟫)| ≤
        directionalCost d n * cap n h (f.angle g t) * h := by
  rw [gap,sample_reading,sample_reading,add_sub_add_right_eq_sub,← mul_sub,abs_mul,
    abs_of_pos (shrink_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (shrink_le _)).trans ?_
  simpa only [div_one,contrast,angle] using
    contrast_cap (fiber d) (g * f.rotation t)
      (readProbe d (shifted p (shrink_pos (2*n)) (bias (2*n) g t))) zero_lt_one hh n 0

end Frame

end Fan

end TruthMines.AngularMoments
