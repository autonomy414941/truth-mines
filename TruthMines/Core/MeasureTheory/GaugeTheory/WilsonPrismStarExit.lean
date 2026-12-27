module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismStarBudget
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonMatchedLimit

/-!
# Prism estimates to a matched Wilson test

Use the all-slice-density row with one-sided log allowance 0.00028.
The input contains the finite sector estimates, a trial on the
spatial probability, and a comparison from the remaining sectors
to the signed cubic compression. The lower clipping comparison
is needed only for the absolute values of the two gate covariances.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PrismStar

open WilsonSlabExit WilsonBallBridge.Geometry BalancedSeam
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SlabTriangle
open _root_.MeasureTheory

variable {H Ω P I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace Ω] [Fintype P] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

structure Input (Q : Pair) (T : H →L[ℂ] H) (e : H) (l : ℝ)
    (μ : Measure Ω) (f : P → Ω → ℝ) (Y : ℝ)
    (U : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ) (c n : ℝ) : Prop where
  triangle : Triangle Q T e l
  lower : Trial μ f (trial T e) Y
  upper : Mixture U a b c n
  nonneg : 0 ≤ n
  signed : centered T e Q.small ≤ n^3

namespace Input

variable {Q : Pair} {T : H →L[ℂ] H} {e : H} {l Y c n : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : P → Ω → ℝ}
    {U : Matrix I J ℝ} {a : I → ℝ} {b : J → ℝ}
    (h : Input Q T e l μ f Y U a b c n)

include h

theorem ratio : Q.small^2 / Q.big ≤ (1+0.004818)^2 :=
  h.triangle.ratio (by norm_num) (h.signed.trans
    (comparison h.nonneg h.upper.bound h.lower.bound))

theorem gates {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F G F' G' : X → ℝ} {u v : ℝ}
    (hf : Four ν F G F' G' (Q.small^2) Q.big) (hu : 0 < u) (hv : 0 < v)
    (hclip : (1-1152/10^9)^2 * Q.big ≤ Q.small^2) :
    |relative ν F G (gate F F' u) (gate G G' v)| ≤ 0.004818 ∧
    |relative ν F G' (gate F F' u) (gate G' G v)| ≤ 0.004818 := by
  refine hf.two_sided hu hv (by norm_num) (by norm_num) h.ratio ?_
  linarith only [hclip,Q.b]

theorem test {N s : ℕ} [NeZero s] {β z : ℝ}
    (hm : Match (triple.pair N β s) Q z) (hz : z ≤ 0.00028) :
    MatchedAspect.Test N β s := by
  apply MatchedAspect.Test.of_perturbed_ratio hm
  · exact h.ratio.trans (by norm_num)
  · linarith only [hz]

end Input

end TruthMines.Core.MeasureTheory.GaugeTheory.PrismStar
