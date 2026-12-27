module

public import TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlaneBudget
public import TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlaneMarks
public import TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlaneSchur
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonMatchedLimit

/-!
# From mixed plane estimates to the two integrated seams

The inputs include the charged and uncharged list bounds, the high
mask bound, a transfer triangle and a lower trial. Matching to the
original Wilson pair uses the same slack even if only a multiplicative
seam comparison is given. Fixed seam fields are not assumed to satisfy
these integrated inequalities.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane

open WilsonSlabExit WilsonBallBridge.Geometry BalancedSeam
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SlabTriangle
open _root_.MeasureTheory

variable {u : Budget} {Q : Pair} {N s : ℕ} [NeZero s] {β z : ℝ}

theorem Budget.Valid.allowance (hu : u.Valid) (hz : z ≤ u.slack) :
    (1+u.gate)/(1-u.gate) * Real.exp z ≤ 1.004975^2 := by
  obtain ⟨_, _, _, _, hg, ht, hs, _, _, _, _, h⟩ := hu
  have hx : 1-u.slack ≤ Real.exp (-z) := by
    linarith only [hz, Real.add_one_le_exp (-z)]
  have h₁ := sub_pos.mpr hs
  have h₂ : Real.exp z ≤ (1-u.slack)⁻¹ := by
    rw [Real.exp_neg] at hx
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le h₁ hx
  have hp : 0 ≤ (1+u.gate)/(1-u.gate) :=
    div_nonneg (by linarith only [hg]) (sub_pos.mpr ht).le
  rw [div_eq_mul_inv _ (1-u.slack)] at h
  exact (mul_le_mul_of_nonneg_left h₂ hp).trans h

theorem Budget.Valid.of_covariance {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F G F' G' : X → ℝ} {d e : ℝ} (hu : u.Valid)
    (hm : Match (triple.pair N β s) Q z) (hz : z ≤ u.slack)
    (hf : Four ν F G F' G' (Q.small^2) Q.big) (hd : 0 < d) (he : 0 < e)
    (hcov : relative ν F G (BalancedSeam.gate F F' d) (BalancedSeam.gate G G' e) ≤ u.gate) :
    MatchedAspect.Test N β s :=
  .of_gates hm hf hd he hu.2.2.2.2.2.1 hcov (hu.allowance hz)

variable {H Ω Ξ P I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype P] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]

structure Input (u : Budget) (Q : Pair) (T : H →L[ℂ] H) (e : H) (l : ℝ)
    (μ : Measure Ω) (f : P → Ω → ℝ) (Y₀ : ℝ)
    (ν : Measure Ξ) (X Y Z : Ξ → ℝ) (p w j k : ℝ)
    (U : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ) (c r n : ℝ) : Prop where
  triangle : Triangle Q T e l
  lower : PrismStar.Trial μ f (trial T e) Y₀
  lists : Lists u.lists ν X Y Z p w j k r
  mix : Mix u U a b c r n
  nonneg : 0 ≤ n
  signed : centered T e Q.small ≤ n^3

namespace Input

variable {T : H →L[ℂ] H} {e : H} {l Y₀ c r n p w j k : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : P → Ω → ℝ}
    {ν : Measure Ξ} {X Y Z : Ξ → ℝ}
    {U : Matrix I J ℝ} {a : I → ℝ} {b : J → ℝ}
    (h : Input u Q T e l μ f Y₀ ν X Y Z p w j k U a b c r n)
    (hu : u.Valid)

include h hu

theorem ratio : Q.small^2 / Q.big ≤ (1+u.gate)^2 := by
  have hg : 0.00001 ≤ u.gate := hu.2.2.2.2.1
  apply h.triangle.ratio (by linarith only [hg])
  exact h.signed.trans (hu.comparison h.nonneg
    (h.mix.bound hu (h.lists.bound hu.1)) h.lower.bound)

theorem gates {A : Type*} [MeasurableSpace A] {π : Measure A}
    {F G F' G' : A → ℝ} {d d' : ℝ}
    (hf : Four π F G F' G' (Q.small^2) Q.big) (hd : 0 < d) (hd' : 0 < d')
    (hclip : (1-1152/10^9)^2 * Q.big ≤ Q.small^2) :
    |relative π F G (BalancedSeam.gate F F' d) (BalancedSeam.gate G G' d')| ≤ u.gate ∧
    |relative π F G' (BalancedSeam.gate F F' d) (BalancedSeam.gate G' G d')| ≤ u.gate := by
  have hg : 0.00001 ≤ u.gate := hu.2.2.2.2.1
  have hn : 0 ≤ u.gate := by linarith only [hg]
  refine hf.two_sided hd hd' hn hu.2.2.2.2.2.1 (h.ratio hu) ?_
  linarith only [hclip, Q.b, mul_le_mul_of_nonneg_right hg Q.b.le,
    mul_nonneg hn (sq_nonneg Q.small)]

theorem test (hm : Match (triple.pair N β s) Q z) (hz : z ≤ u.slack) :
    MatchedAspect.Test N β s := by
  have hg : 0.00001 ≤ u.gate := hu.2.2.2.2.1
  have ht : u.gate < 1 := hu.2.2.2.2.2.1
  have h₁ : (1+u.gate)^2 ≤ (1+u.gate)/(1-u.gate) := by
    rw [le_div_iff₀ (sub_pos.mpr ht)]
    linarith only [mul_nonneg (sq_nonneg u.gate)
      (show 0 ≤ 1+u.gate by linarith only [hg])]
  exact MatchedAspect.Test.of_match hm ((h.ratio hu).trans h₁) (hu.allowance hz)

end Input

end TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane
