module

public import TruthMines.WeightedFourier.Pitch
public import TruthMines.WeightedFourier.Witness

/-!
# A lower bound on the cost of every transport plan
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open TruthMines.FourierCritical.Examples FourierTransport.Sharp Finset

namespace Profile

variable {W : Profile} {p s : ℝ} {d n : ℕ} [NeZero d] {U : ℕ → Pair d}

lemma witness_total (h : Pattern U p (W.pitch p s) (n+1)) (hs : 0 < s) {u : ℝ} (hu : 0 < u) :
    (Sharp.spacing d ⌈p⌉₊ / 6)^p * (s * (share p / 24)) ≤
      ∫ x, witness U (n+1) p x ∂law (fun i => (U i).l) p (W.portion u n) (n+1) := by
  have hp := zero_lt_one.trans_le h.hp
  have ht := W.portion_mem hu n
  have hc := witness_cont U (n+1) hp
  have he (i : ℕ) (hi : i < n+1) := (moved_inside i (h.left i hi)).int (hc.comp shrink_cont)
  rw [law_integral hp (fun i => (ht i).1) hc.measurable (witness_zero U (n+1) hp) he,
    ← W.pitch_moment hp hs u n,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (witness_layer h (mem_range.mp hi))
    (mul_nonneg (mass_pos_of_pos hp i).le (ht i).1)

lemma separated (h : Pattern U p (W.pitch p s) (n+1)) (hs : 0 < s) {u : ℝ} (hu : 0 < u)
    {γ : Measure (Space d × Space d)} [IsProbabilityMeasure γ]
    (hl : γ.fst = law (fun i => (U i).l) p (W.portion u n) (n+1))
    (hr : γ.snd = law (fun i => (U i).r) p (W.portion u n) (n+1)) :
    Integrable (fun z => dist z.1 z.2 ^ p) γ ∧
      (Sharp.spacing d ⌈p⌉₊ / 6)^p * (s * (share p / 24)) ≤ ∫ z, dist z.1 z.2 ^ p ∂γ := by
  have hp := zero_lt_one.trans_le h.hp
  exact Inside.cost_lower (law_inside h.left) (law_inside h.right) hp.le hl hr
    (witness_cont U _ hp) (witness_total h hs hu) (against_target U _ hp _)

end Profile

end TruthMines.WeightedFourier
