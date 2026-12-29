module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.TimeOffsets

/-!
# Triangular averages of the axial correlator

The first block is enumerated backwards and the second forwards.
For block size m and minimum separation d, the pairwise lags are
exactly d + i + j with 0 ≤ i,j < m.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N d m : ℕ}

/-- A positive weighted average over lags from d to d+2m−2. -/
def blockMean (f : ℕ → ℝ) (d m : ℕ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin m, f (d + i.val + j.val)) / (m : ℝ) ^ 2

private def timeIndex (d : ℕ) (hm : 0 < m) (a : Slots m) : Fin (d + 2 * m) :=
  ⟨if a.1 = 0 then m - 1 - a.2.val else m - 1 + d + a.2.val, by
    have := a.2.isLt
    split <;> omega⟩

private theorem timeIndex_injective (d : ℕ) (hm : 0 < m) (a : Fin 2) :
    Function.Injective (fun i => timeIndex d hm (a, i)) := by
  intro i j h
  have h' := congrArg Fin.val h
  apply Fin.ext
  by_cases ha : a = 0 <;> simp only [timeIndex, ha, ite_true, ite_false] at h' <;> omega

private theorem lag (d : ℕ) (hm : 0 < m) (i j : Fin m) :
    (timeIndex d hm (0, i)).val + (d + i.val + j.val) = (timeIndex d hm (1, j)).val := by
  simp only [timeIndex, ite_true, one_ne_zero, ite_false]
  omega

/-- The absolute error for two m-plaquette averages gains a factor √m
over the pointwise bound. At m=1 this is a single separation. -/
theorem wilson_axial (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}, IsEvenTimePeriodicLimit N β μ →
      ∀ {d m : ℕ}, 0 < m → Real.sqrt m * rate β ≤ 1 → 2 * (d + 2 * m) ≤ tileScale β →
        |blockMean (plaquetteAxialCorrelator β μ) d m -
          blockMean (suNFreeMaxwellWickCovariance N) d m| ≤ C * (rate β / Real.sqrt m) := by
  obtain ⟨C, hC, h⟩ := covariance_limit hN
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with β hβ
  intro μ hμ d m hm hs hsize
  have hd : 2 ≤ d + 2 * m := by omega
  let p := fun a => magnetic hd (timeIndex d hm a)
  have hp (a : Fin 2) : Function.Injective (fun i => p (a, i)) :=
    (magnetic_injective hd).comp (timeIndex_injective d hm a)
  have hpair (i j : Fin m) :
      infiniteCovariance β μ (p (0, i)) (p (1, j)) =
        plaquetteAxialCorrelator β μ (d + i.val + j.val) ∧
      wickValue N (p (0, i)) (p (1, j)) = suNFreeMaxwellWickCovariance N (d + i.val + j.val) :=
    magnetic_pair hd hμ _ _ _ (lag d hm i j)
  have hc := hβ (of_evenTimePeriodicLimit hμ) (b := fun _ => d + 2 * m)
    (fun _ => hsize) hm hs p hp
  simp_rw [fun i j => (hpair i j).1, fun i j => (hpair i j).2] at hc
  exact hc

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
