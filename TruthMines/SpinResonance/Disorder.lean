module

public import TruthMines.SpinResonance.Window
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open Set MeasureTheory
open scoped ENNReal

/-- Uniform disorder on [-W,W] for positive W. -/
def siteLaw (W : ℝ) : Measure ℝ :=
  if 0 < W then ProbabilityTheory.cond volume (Icc (-W) W) else Measure.dirac 0

instance (W : ℝ) : IsProbabilityMeasure (siteLaw W) where
  measure_univ := by
    unfold siteLaw
    split
    next h =>
      rw [ProbabilityTheory.cond_apply measurableSet_Icc, inter_univ, Real.volume_Icc]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
        ENNReal.ofReal_ne_top
    next => simp

theorem siteLaw_interval {W a b : ℝ} (hW : 0 < W) (ha : -W ≤ a) (hb : b ≤ W)
    (hab : a ≤ b) : (siteLaw W).real (Icc a b) = (b-a)/(2*W) := by
  simp only [siteLaw, hW, ↓reduceIte]
  rw [Measure.real_def, ProbabilityTheory.cond_apply measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Icc ha hb), Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  rw [show W - -W = 2*W by ring, div_eq_mul_inv, mul_comm]

abbrev lineLaw (W : ℝ) (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => siteLaw W

abbrev otherLaw (W : ℝ) (n : ℕ) : Measure (Background n) :=
  (lineLaw W n).prod ((lineLaw W (buffer n)).prod ((lineLaw W (buffer n)).prod (siteLaw W)))

/-- Independent field entries on the window, including both buffers. -/
abbrev fieldLaw (W : ℝ) (n : ℕ) : Measure (Fields n) :=
  (otherLaw W n).prod (siteLaw W)

theorem real_pi {ι A : Type*} [Fintype ι] [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (s : ι → Set A) :
    (Measure.pi (fun _ : ι => μ)).real (univ.pi s) = ∏ i, μ.real (s i) := by
  simp only [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]

theorem fiber_lower {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set A} {D : Set (A × B)} {c : ℝ}
    (hs : MeasurableSet S) (hd : MeasurableSet D) (hc : 0 ≤ c)
    (h : ∀ a ∈ S, c ≤ ν.real (Prod.mk a ⁻¹' D)) :
    μ.real S * c ≤ (μ.prod ν).real D := by
  have h₀ : (ENNReal.ofReal c) * μ S ≤ (μ.prod ν) D := by
    rw [Measure.prod_apply hd, ← setLIntegral_const, ← lintegral_indicator hs]
    apply lintegral_mono
    exact Set.indicator_le (fun a ha =>
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).mpr (h a ha))
  have h₁ := ENNReal.toReal_mono (measure_ne_top _ _) h₀
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, mul_comm] at h₁

end TruthMines.SpinResonance
