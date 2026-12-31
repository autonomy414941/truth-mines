module

public import TruthMines.Results.WeightedFourier.Pitch
public import TruthMines.Results.WeightedFourier.Witness

/-!
# A lower bound on the cost of every transport plan
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

namespace Profile

variable {W : Profile} {p s : ℝ} {d n : ℕ} [NeZero d] {U : ℕ → Pair d}

lemma witness_sum {a : ℝ} {r t : ℕ → ℝ} (h : Pattern U a r (n+1)) (hp : 0 < p)
    (ht : ∀ i, t i ∈ Icc (0:ℝ) 1) :
    (TruthMines.Core.Analysis.FourierTransport.Sharp.spacing d ⌈a⌉₊ / 6)^p *
        (∑ i ∈ range (n+1), mass p i * t i * (radius i * r i)^p) ≤
      ∫ x, witness U (n+1) p x ∂law (fun i => (U i).l) p t (n+1) := by
  have hc := witness_cont U (n+1) hp
  have he (i : ℕ) (hi : i < n+1) := (moved_inside i (h.left i hi)).int (hc.comp shrink_cont)
  rw [law_integral hp (fun i => (ht i).1) hc.measurable (witness_zero U (n+1) hp) he,
    mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (layer_bound h hp (mem_range.mp hi))
    (mul_nonneg (mass_pos_of_pos hp i).le (ht i).1)

lemma witness_total (h : Pattern U p (W.pitch p s) (n+1)) (hs : 0 < s) {u : ℝ} (hu : 0 < u) :
    (TruthMines.Core.Analysis.FourierTransport.Sharp.spacing d ⌈p⌉₊ / 6)^p * (s * (share p / 24)) ≤
      ∫ x, witness U (n+1) p x ∂law (fun i => (U i).l) p (W.portion u n) (n+1) := by
  have hp := zero_lt_one.trans_le h.hp
  rw [← W.pitch_moment hp hs u n]
  exact witness_sum h hp (W.portion_mem hu n)

lemma separated (h : Pattern U p (W.pitch p s) (n+1)) (hs : 0 < s) {u : ℝ} (hu : 0 < u)
    {γ : Measure (Space d × Space d)} [IsProbabilityMeasure γ]
    (hl : γ.fst = law (fun i => (U i).l) p (W.portion u n) (n+1))
    (hr : γ.snd = law (fun i => (U i).r) p (W.portion u n) (n+1)) :
    Integrable (fun z => dist z.1 z.2 ^ p) γ ∧
      (TruthMines.Core.Analysis.FourierTransport.Sharp.spacing d ⌈p⌉₊ / 6)^p * (s * (share p / 24)) ≤ ∫ z, dist z.1 z.2 ^ p ∂γ := by
  have hp := zero_lt_one.trans_le h.hp
  exact Inside.cost_lower (law_inside h.left) (law_inside h.right) hp.le hl hr
    (witness_cont U _ hp) (witness_total h hs hu) (against_target U _ hp _)

end Profile

end TruthMines.WeightedFourier
