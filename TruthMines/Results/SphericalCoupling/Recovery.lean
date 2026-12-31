module

public import TruthMines.Results.SphericalCoupling.Bump

/-!
# Localized interpolation of dual test functions
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.EvenSlicing.Slice

variable {d m : ℕ} {P : Gauge} (A : Averages d) (E : Envelope d m P)

def recovery (N : ℕ) :=
  ∑ i ∈ Finset.range (N+1), A.smooth (scale (i+1)) (E.mid * block A E N i)

theorem sandwich (N : ℕ) (b : Disk d) :
    (E.u b - Averages.errorTerm P N) * bump A N b.val ≤ recovery A E N b.val ∧
    recovery A E N b.val ≤ (E.v b + Averages.errorTerm P N) * bump A N b.val := by
  have h := A.sandwich_sum E N b (block A E N) (fun _ hi => block_bounds A E hi)
  rwa [partition] at h

lemma narrow {f : Test d} {r : ℝ} (hf : vanishes f r) {i : ℕ} (hi : 1 ≤ i) :
    vanishes (A.smooth (scale i) f) (r+1/256) := by
  intro x hx
  have e := A.smooth_mem (scale_pos i) (x := x) (a := 0) (b := 0) (f := f) fun z hz => by
    have hc := norm_sub_le (x+z) z
    rw [add_sub_cancel_right] at hc
    rw [Icc_self, mem_singleton_iff]
    exact hf _ (by linarith [scale_anti hi, show scale 1 = 1/256 by norm_num [scale]])
  exact e.2.antisymm e.1

lemma bump_vanishes (N : ℕ) : vanishes (bump A N) 1 :=
  fun _ hx => narrow A (narrow A (veil_vanishes A N 1) (by decide)) (by decide) _
    (by linarith)

lemma block_vanishes (N i : ℕ) : vanishes (block A E N i) (3/4+1/256) := by
  intro x hx
  rw [block,ContinuousMap.sub_apply,narrow A (restricted_vanishes A E N (i+1))
    (show 1 ≤ i+2 by omega) x hx]
  cases i with
  | zero => simp [restrictedGate,gate_start]
  | succ i =>
    rw [narrow A (restricted_vanishes A E N (i+1)) (by omega) x hx, sub_zero]

lemma recovery_vanishes (N : ℕ) : vanishes (recovery A E N) 1 := by
  intro x hx
  rw [recovery,ContinuousMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hw : vanishes (E.mid * block A E N i) (3/4+1/256) := by
    intro y hy
    rw [ContinuousMap.mul_apply,block_vanishes A E N i y hy,mul_zero]
  exact narrow A hw (by omega : 1 ≤ i+1) x (by linarith)

end TruthMines.SphericalCoupling
