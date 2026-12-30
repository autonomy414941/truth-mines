module

public import TruthMines.Results.CriticalFourierDisk.Aperture

/-!
# A summable local charge for the squared increments
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier
open Finset

variable {d m N i : ℕ} {P : Gauge} (E : Envelope d m P) (p : ℝ)

def region (d : ℕ) := closedBall (0 : Space d) 5

def part (N i : ℕ) : Space d → ℝ :=
  (region d).indicator fun x =>
    band (aperture E N x ^ (p-1)) (reach i ^ (p-1))

def amount (N i : ℕ) := ∫ x, part E p N i x

def budget (d : ℕ) (p : ℝ) := volume.real (region d) * total (p-1)

lemma part_nn (N i : ℕ) (x : Space d) : 0 ≤ part E p N i x :=
  indicator_nonneg (fun _ _ => band_nn (Real.rpow_nonneg (ap_pos E _ _).le _)
    (Real.rpow_pos_of_pos (reach_pos _) _)) _

lemma amount_nn (N i : ℕ) : 0 ≤ amount E p N i := integral_nonneg (part_nn E p N i)

lemma part_int (N i : ℕ) : Integrable (part E p N i) := by
  have hv : volume (region d) < ∞ := measure_closedBall_lt_top
  have hm : MeasurableSet (region d) := measurableSet_closedBall
  apply (integrable_indicator_iff hm).mpr
  refine (integrableOn_const (C := (1:ℝ)) hv.ne).mono' ?_ (ae_of_all _ fun x => ?_)
  · have := ap_meas E N
    unfold band
    fun_prop
  rw [Real.norm_of_nonneg (band_nn (Real.rpow_nonneg (ap_pos E _ _).le _)
    (Real.rpow_pos_of_pos (reach_pos _) _))]
  exact band_unit (Real.rpow_pos_of_pos (reach_pos _) _)

lemma amount_sum (hp' : 1 < p) (N J : ℕ) :
    (∑ i ∈ range (J+1), amount E p N i) ≤ budget d p := by
  have hi (i : ℕ) (_ : i ∈ range (J+1)) := part_int E p N i
  have hm : MeasurableSet (region d) := measurableSet_closedBall
  have hv : volume (region d) < ∞ := measure_closedBall_lt_top
  unfold amount budget
  rw [← integral_finsetSum _ hi,← smul_eq_mul,← integral_indicator_const _ hm]
  apply integral_mono (integrable_finsetSum _ hi)
    ((integrable_indicator_iff hm).mpr (integrableOn_const (C := total (p-1)) hv.ne))
  intro x
  by_cases hx : x ∈ region d
  · simp only [part,indicator_of_mem hx,reach_eq]
    exact band_sum (by linarith : 0 < p-1) (Real.rpow_nonneg (ap_pos E N x).le _)
      (by norm_num) J
  simp [part,indicator_of_notMem hx]

end TruthMines.CriticalFourierDisk
