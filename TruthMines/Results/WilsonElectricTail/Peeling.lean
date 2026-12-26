module

public import TruthMines.Results.WilsonElectricTail.HalfIntegral

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Only after averaging both halves can one discard the two incident time
plaquettes at a bounded cost. The reduced integrand still has a sign. -/
theorem peel (μ : Measure X) [IsProbabilityMeasure μ]
    {b : ℝ} (hb : 0 ≤ b) {K : X → X → ℝ} {F : Frame X}
    (hK : RP K) (hF : Regular F) (n : ℕ) :
    Real.exp (-2*b) * assemble μ K (reduced b n F) ≤ assemble μ K (inserted b n F) := by
  let A := cutKernel K (inserted b n F)
  let B := cutKernel K (reduced b n F)
  let c := Real.exp (-2*b)
  have hr : RP B := (hK.pull continuous_fst).mul (rpReduced hb hF n)
  have hd : RP (fun l r => A l r - c * B l r) := by
    convert hr.mul (rpRemaining hb) using 1
    funext l r
    dsimp only [A,B,c,cutKernel,lift,reduced,inserted,remnant]
    rw [← Real.exp_add, show -b + -b = -2*b by ring]
    ring
  have ha : RP A := by
    have e := hd.add (hr.scale (Real.exp_pos (-2*b)).le)
    change RP (fun l r => A l r - c * B l r + c * B l r) at e
    simp only [sub_add_cancel] at e
    exact e
  have h := hd.mean (μ.prod du)
  rw [integral_sub (cInt (by exact ha.cont)) (cInt (by exact continuous_const.mul hr.cont)),
    integral_const_mul, sub_nonneg] at h
  rw [← half_integral μ hK (hF.trim b n) hr, ← half_integral μ hK (hF.split b n) ha]
  exact h

end TruthMines.Results.WilsonElectricTail
