module

public import TruthMines.Results.MixedSlicing.Eligible

/-!
# Uniform heights for the localized interpolation terms
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d m N i : ℕ} {P : Gauge} {s : ℝ} (E : Envelope d m P)

lemma slope_le (P : Gauge) (i : ℕ) :
    WeakSlicing.slope P i * width i ≤ coefficient P i := by
  have hw := width_pos i
  calc
    _ ≤ WeakSlicing.slope P i * (16 * width i) :=
      mul_le_mul_of_nonneg_left (by linarith) (WeakSlicing.slope_pos ..).le
    _ = 272^P.p * P.cost (16 * width i) := P.normalize (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (P.mono (by positivity) (by unfold reach; linarith)) (by positivity)

lemma comm_height (N i : ℕ) (hs : 0 < s) (hw : s ≤ width i) (x : Space d) :
    |(averaging d).commutator E N i s x| ≤ coefficient P i := by
  rw [comm_value E N i hs]
  apply (abs_integral_le_integral_abs ..).trans
  refine (integral_mono (compact_int (by unfold increment offsetAt; fun_prop))
    (integrable_const (coefficient P i)) (fun z => ?_)).trans_eq (by simp)
  exact (increment_size E N x ((offset_le hs z).trans hw)).trans (slope_le P i)

end TruthMines.MixedSlicing
