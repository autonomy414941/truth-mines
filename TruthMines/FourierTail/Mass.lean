module

public import TruthMines.FourierTail.Mixture

/-!
# Recovering the prescribed distribution from the mixture
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

variable {X : Type*} [MeasurableSpace X] [Zero X] {a b : ℝ} {M : Budget a b}
  {d : ℕ} {t g : ℕ → ℝ} {P : ℕ → Measure X} [∀ i, IsProbabilityMeasure (P i)]

theorem Admissible.exact_mass (A : Admissible M d t g) {s : Set X} (hs : MeasurableSet s)
    (h0 : (0:X) ∉ s) (N : ℕ) (h : ∀ i, ∀ᵐ x ∂P i, x ∈ s ↔ i ≤ N) :
    (mix g P).real s = g N := by
  have he (i : ℕ) (hi : i ≤ N) : P i s = 1 := by
    apply (prob_compl_eq_zero_iff hs).mp
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h i] with x hx using fun ht => ht (hx.mpr hi)
  have hz (i : ℕ) (hi : i ∉ range (N+1)) :
      (ENNReal.ofReal (increment g i) • P i) s = 0 := by
    have hu : P i s = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [h i] with x hx using fun ht =>
        hi (mem_range.mpr (Nat.lt_succ_of_le (hx.mp ht)))
    rw [Measure.smul_apply,hu,smul_zero]
  have hw : mix g P s = ENNReal.ofReal (g N) := by
    rw [mix,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ hs,
      Set.indicator_of_notMem h0,smul_zero,add_zero,pieces,Measure.sum_apply _ hs,
      tsum_eq_sum hz]
    refine Eq.trans ?_ (congrArg ENNReal.ofReal (cumulative g N))
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => A.positive i)]
    exact sum_congr rfl fun i hi => by
      rw [Measure.smul_apply,he i (Nat.le_of_lt_succ (mem_range.mp hi)),smul_eq_mul,mul_one]
  rw [Measure.real,hw,ENNReal.toReal_ofReal (A.nn N)]

end TruthMines.FourierTail
