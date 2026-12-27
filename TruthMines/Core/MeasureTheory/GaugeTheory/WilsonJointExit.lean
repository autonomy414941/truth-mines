module

public import TruthMines.Core.MeasureTheory.GaugeTheory.JointPrices111

/-!
# From joint spatial prices to both integrated seam tests

The finite trial, orthogonal coordinates, signed comparison and
clipping are explicit hypotheses. Their numerical budgets imply an
excess bound, usable either directly or after a further drift comparison.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.JointSector

open WilsonSlabExit WilsonBallBridge.Geometry BalancedSeam DriftKernel
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SlabTriangle
open _root_.MeasureTheory

variable {u : Budget} {Q : Pair} {N s : ℕ} [NeZero s] {β z : ℝ}
    {H Ω P I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] [Fintype P] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]

structure Input (u : Budget) (Q : Pair) (T : H →L[ℂ] H) (e : H) (l : ℝ)
    (μ : Measure Ω) (f : P → Ω → ℝ) (C Y : ℝ)
    (U : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ) (c r n : ℝ) : Prop where
  triangle : Triangle Q T e l
  lower : HexagonTrial.Trial u.entry μ f (trial T e) C Y
  mix : Mix u U a b c r n
  nonneg : 0 ≤ n
  signed : centered T e Q.small ≤ n^3
  clip : (1-1152/10^9)^2 * Q.big ≤ Q.small^2

namespace Input

variable {T : H →L[ℂ] H} {e : H} {l C Y c r n : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : P → Ω → ℝ}
    {U : Matrix I J ℝ} {a : I → ℝ} {b : J → ℝ}
    (h : Input u Q T e l μ f C Y U a b c r n) (hu : u.Valid)

include h hu

theorem ratio : Q.small^2/Q.big ≤ (1+u.gate)^2 := by
  have hg : 0 ≤ u.gate := hu.2.2.2.2.2.1
  apply h.triangle.ratio hg
  exact h.signed.trans (hu.comparison h.nonneg (h.mix.bound hu) (h.lower.lower hu.2.1))

theorem enough (hz : z ≤ u.slack) : Enough Q z := by
  have hg : 0 ≤ u.gate := hu.2.2.2.2.2.1
  have he := DriftGraph.reference hg (h.ratio hu) h.clip
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hp⟩ := hu
  exact ⟨by linarith only [he, hz, hp]⟩

theorem gates {A : Type*} [MeasurableSpace A] {π : Measure A}
    {F G F' G' : A → ℝ} {d d' : ℝ}
    (hf : Four π F G F' G' (Q.small^2) Q.big) (hd : 0 < d) (hd' : 0 < d') :
    |relative π F G (gate F F' d) (gate G G' d')| + u.slack/2 ≤ 0.00495 ∧
    |relative π F G' (gate F F' d) (gate G' G d')| + u.slack/2 ≤ 0.00495 :=
  (h.enough hu le_rfl).gates hf hd hd'

theorem test (hm : Match (triple.pair N β s) Q z) (hz : z ≤ u.slack) :
    MatchedAspect.Test N β s :=
  (h.enough hu hz).test hm

theorem drift {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {π : Measure A} {ν : Measure B} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {F : A → ℝ} {G : B → ℝ} {R : Pair}
    (hc : u.gate ≤ 0.004838) (hx : DriftGraph.Exterior π ν F G R Q 0.65) :
    Enough R 0.00006 := by
  have hg : 0 ≤ u.gate := hu.2.2.2.2.2.1
  exact hx.enough111 ((h.ratio hu).trans (by gcongr)) h.clip

end Input

end TruthMines.Core.MeasureTheory.GaugeTheory.JointSector
