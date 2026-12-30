module

public import TruthMines.Results.CriticalFourierDisk.Bills

/-!
# Square summation of the charges in the transport dual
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
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

variable {d m N : ℕ} {p K B : ℝ} {μ ν : Measure (Disk d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {P : Gauge}

structure Bounded (f : ℝ → ℝ) (p B : ℝ) : Prop where
  nn : 0 ≤ B
  sq : ∀ N : ℕ, (∑ i ∈ range (N+1), ratio f p i ^ 2) ≤ B ^ 2

def multiplier (d : ℕ) (p : ℝ) :=
  surcharge p * (2 * √(budget d p) + √(volume.real (region d)) + 1)

lemma multiplier_pos (d : ℕ) (p : ℝ) : 0 < multiplier d p :=
  mul_pos (surcharge_pos p) (by positivity)

lemma Bounded.first {f : ℝ → ℝ} (hb : Bounded f p B) : ratio f p 0 ≤ B := by
  have he := hb.sq 0
  simp only [zero_add,range_one,sum_singleton] at he
  exact le_of_sq_le_sq he hb.nn

lemma Bounded.sum {f : ℝ → ℝ} (hb : Bounded f p B)
    {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (hs : (∑ i ∈ range (N+1), g i) ≤ budget d p) :
    (∑ i ∈ range (N+1), ratio f p i * √(g i)) ≤ B * √(budget d p) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt (range (N+1)) (ratio f p) (fun i => √(g i))).trans ?_
  simp only [Real.sq_sqrt (hg _)]
  exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨hb.nn,hb.sq N⟩) (Real.sqrt_le_sqrt hs)
    (Real.sqrt_nonneg _) hb.nn

variable (Q : Estimate μ ν p K) (G : Growth P p) (E : Envelope d m P) (hb : Bounded P.cost p B)
include Q G hb

lemma interpolant (N : ℕ) :
    delta μ ν ((averaging d).toAverages.interpolant E N) ≤ K * multiplier d p * B := by
  have hK := Q.nn
  have hz := surcharge_pos p
  have hh := mul_nonneg hK hz.le
  have ha := hb.sum (amount_nn E p N) (amount_sum E p G.gt N N)
  have he := amount_sum E p G.gt N (N+1)
  rw [sum_range_succ'] at he
  have hc := hb.sum (N := N) (g := fun j => amount E p N (j+1))
    (fun j => amount_nn E p N (j+1))
    ((le_add_of_nonneg_right (amount_nn E p N 0)).trans he)
  have ht := sum_le_sum (s := range (N+1)) fun i hi =>
    centered_bill Q G E (Nat.lt_succ_iff.mp (mem_range.mp hi))
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at ht
  rw [Convolver.decompose,map_add,map_sum]
  refine (add_le_add (ht.trans (add_le_add (mul_le_mul_of_nonneg_left ha hh)
    (mul_le_mul_of_nonneg_left hc hh))) (coarse_bill Q G E)).trans ?_
  unfold multiplier
  linarith [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb.first (Real.sqrt_nonneg (volume.real (region d)))) hh,
    mul_nonneg hh hb.nn]

omit Q G hb in
theorem of_interpolants {L : ℝ}
    (h : ∀ N, delta μ ν ((averaging d).toAverages.interpolant E N) ≤ L) :
    (∫ x, E.u x ∂μ) - (∫ x, E.v x ∂ν) ≤ L := by
  let A := (averaging d).toAverages
  have he (N : ℕ) := integrated_bound μ ν E.u E.v
    (F := fun x => A.interpolant E N x.val) (by fun_prop)
    (h N)
    (fun x => (A.sandwich E N x).1) (fun x => (A.sandwich E N x).2)
  have hh := le_of_tendsto_of_tendsto
    tendsto_const_nhds (tendsto_const_nhds.add ((Averages.error_limit P).const_mul 2))
      (Eventually.of_forall he)
  simpa only [mul_zero,add_zero] using hh

theorem envelope_bound :
    (∫ x, E.u x ∂μ) - (∫ x, E.v x ∂ν) ≤ K * multiplier d p * B :=
  of_interpolants E (interpolant Q G E hb)

end TruthMines.CriticalFourierDisk
