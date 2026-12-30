module

public import TruthMines.Results.CramerWold.Upper
public import Mathlib.Probability.Distributions.Pareto
public import TruthMines.Core.Probability.ProbabilityMixtures

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Pareto variable used in the sharpness examples
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

namespace Sharp

open ProbabilityTheory

variable {s t a p : ℝ}

def law (s : ℝ) := paretoMeasure 1 s

lemma probability (hs : 1 < s) : IsProbabilityMeasure (law s) :=
  isProbabilityMeasure_paretoMeasure one_pos (by linarith)

lemma pareto_tail (hs : 1 < s) (ht : 1 ≤ t) (f : ℝ → ℝ) :
    (∫ x in Ici t, f x ∂law s) = ∫ x in Ioi t, s*x^(-(s+1))*f x := by
  rw [law,paretoMeasure,setIntegral_withDensity_eq_setIntegral_toReal_smul (f := paretoPDF 1 s)
    (by unfold paretoPDF; fun_prop) (ae_of_all _ (fun x => ENNReal.ofReal_lt_top)) _
    measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' := ht.trans (mem_Ioi.mp hx).le
  have hp := paretoPDFReal_nonneg zero_le_one (by linarith : 0 ≤ s) x
  rw [paretoPDF,ENNReal.toReal_ofReal hp,smul_eq_mul,paretoPDFReal,
    ite_eq_left hx',Real.one_rpow,mul_one]

lemma tail_eq (hs : 1 < s) (ht : 1 ≤ t) : (law s).real (Ici t) = t^(-s) := by
  have ht' : 0 < t := by linarith
  have he := pareto_tail hs ht (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at he
  rw [he,integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) ht',
    show -(s+1)+1 = -s by ring]
  have h : 0 < s := by linarith
  field_simp

lemma support (hs : 1 < s) : ∀ᵐ x ∂law s, 1 ≤ x := by
  have := probability hs
  rw [ae_iff_prob_eq_one (by fun_prop),← ENNReal.toReal_eq_one_iff]
  change (law s).real (Ici 1) = 1
  rw [tail_eq hs le_rfl,Real.one_rpow]

lemma pareto_integral (hs : 1 < s) (f : ℝ → ℝ) :
    (∫ x, f x ∂law s) = ∫ x in Ioi (1:ℝ), s*x^(-(s+1))*f x := by
  have he := pareto_tail hs le_rfl f
  rwa [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂law s, x ∈ Ici (1:ℝ) from support hs)] at he

lemma pareto_power (hs : 1 < s) (hp : p < s) :
    (∫ x, x^p ∂law s) = s/(s-p) := by
  rw [pareto_integral hs]
  have he : (∫ x in Ioi (1:ℝ), s*x^(-(s+1))*x^p) = ∫ x in Ioi (1:ℝ), s*x^(p-s-1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' := zero_lt_one.trans (mem_Ioi.mp hx)
    rw [mul_assoc,← Real.rpow_add hx',show -(s+1)+p = p-s-1 by ring]
  rw [he,integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
    Real.one_rpow,show p-s-1+1 = -(s-p) by ring,neg_div_neg_eq]
  ring

lemma pareto_int (hs : 1 < s) (hp : p < s) :
    Integrable (fun x => x^p) (law s) := by
  by_contra h
  have he := pareto_power hs hp
  rw [integral_undef h] at he
  exact (div_pos (by linarith : 0 < s) (sub_pos.mpr hp)).ne he

lemma mean (hs : 1 < s) : (∫ x, x ∂law s) = s/(s-1) := by
  simpa using pareto_power hs hs

lemma first (hs : 1 < s) : Integrable (fun x => x) (law s) := by
  simpa using pareto_int hs hs

end Sharp

end TruthMines.CramerWold
