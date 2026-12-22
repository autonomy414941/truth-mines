module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickEnergyApproximation
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Fourier.Inversion

/-! # Fourier pair for the actual translated Cauchy probability

The scalar half-plane Poisson kernel and its Fourier multiplier, with Mathlib’s
Fourier normalization and with scale zero interpreted as a point mass. -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.Poisson

open _root_.MeasureTheory ProbabilityTheory Set FourierTransform
open scoped FourierTransform NNReal ENNReal
open TemporalSpectrum

/-- On two opposite half-lines a piecewise complex exponential has its exact integral. -/
private theorem two_sides {p q : ℂ} (hp : p.re < 0) (hq : 0 < q.re)
    {f : ℝ → ℂ} (hr : EqOn f (fun x : ℝ => Complex.exp (p*x)) (Ioi 0))
    (hl : EqOn f (fun x : ℝ => Complex.exp (q*x)) (Iic 0)) :
    Integrable f ∧ (∫ x, f x) = -1/p + 1/q := by
  have ir := (integrableOn_exp_mul_complex_Ioi hp 0).congr_fun hr.symm measurableSet_Ioi
  have il := (integrableOn_exp_mul_complex_Iic hq 0).congr_fun hl.symm measurableSet_Iic
  have i : Integrable f := by
    simpa only [← compl_Ioi,union_compl_self,integrableOn_univ] using ir.union il
  refine ⟨i,?_⟩
  rw [← integral_add_compl (s:=Ioi 0) measurableSet_Ioi i, compl_Ioi,
    setIntegral_congr_fun measurableSet_Ioi hr,setIntegral_congr_fun measurableSet_Iic hl,
    integral_exp_mul_complex_Ioi hp,integral_exp_mul_complex_Iic hq]
  simp

/-- Fourier multiplier of the centered half-plane Poisson probability. -/
def evenDamping (a t : ℝ) : ℂ := Complex.exp ((-2*Real.pi*a*|t|:ℝ):ℂ)

private theorem evenDamping_integrable (a : ℝ) (ha : 0 < a) : Integrable (evenDamping a) := by
  have hp : (((-2*Real.pi*a:ℝ):ℂ)).re < 0 := by simp; positivity
  have hq : 0 < (((2*Real.pi*a:ℝ):ℂ)).re := by simp; positivity
  refine (two_sides hp hq ?_ ?_).1
  · intro u hu
    simp [evenDamping,abs_of_pos (show 0<u from hu)]
  · intro u hu
    simp only [evenDamping,abs_of_nonpos (show u≤0 from hu)]
    congr 1
    push_cast
    ring

theorem fourier_evenDamping (a : ℝ≥0) (ha : a ≠ 0) (x : ℝ) :
    𝓕 (evenDamping a) x = (cauchyPDFReal 0 a x:ℂ) := by
  have hap : 0 < (a:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
  let p : ℂ := -2*(Real.pi:ℂ)*((a:ℂ)+(x:ℂ)*Complex.I)
  let q : ℂ := 2*(Real.pi:ℂ)*((a:ℂ)-(x:ℂ)*Complex.I)
  have hp : p.re < 0 := by dsimp [p]; simp; positivity
  have hq : 0 < q.re := by dsimp [q]; simp; positivity
  let f := fun u : ℝ => Complex.exp (((-2*Real.pi*u*x:ℝ):ℂ)*Complex.I) • evenDamping a u
  have hr : EqOn f (fun u : ℝ => Complex.exp (p*u)) (Ioi 0) := by
    intro u hu
    dsimp [f,evenDamping]
    rw [← Complex.exp_add,abs_of_pos (show 0<u from hu)]
    congr 1
    dsimp [p]
    push_cast
    ring
  have hl : EqOn f (fun u : ℝ => Complex.exp (q*u)) (Iic 0) := by
    intro u hu
    dsimp [f,evenDamping]
    rw [← Complex.exp_add,abs_of_nonpos (show u≤0 from hu)]
    congr 1
    dsimp [q]
    push_cast
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ u, f u) = _
  rw [(two_sides hp hq hr hl).2, cauchyPDFReal_def]
  have p0 : p ≠ 0 := fun h => by rw [h] at hp; exact (lt_irrefl _ hp)
  have q0 : q ≠ 0 := fun h => by rw [h] at hq; exact (lt_irrefl _ hq)
  have d0 : ((x^2+(a:ℝ)^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have pi0 : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [sub_zero,Complex.ofReal_mul,Complex.ofReal_inv]
  field_simp [p0,q0,d0,pi0]
  dsimp [p,q]
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem cauchy_character_zero (a : ℝ≥0) (ha : a ≠ 0) (e : ℝ) :
    (∫ u, energyCharacter u e ∂(cauchyMeasure 0 a)) = evenDamping a e := by
  have hap : 0 < (a:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
  have hc : Continuous (evenDamping a) := by unfold evenDamping; fun_prop
  have eqF : 𝓕 (evenDamping a) = fun x => (cauchyPDFReal 0 a x:ℂ) :=
    funext (fourier_evenDamping a ha)
  have hi : Integrable (𝓕 (evenDamping a)) := by
    rw [eqF]
    exact Complex.ofRealCLM.integrable_comp (integrable_cauchyPDFReal 0 (γ:=a))
  have inv := (evenDamping_integrable a hap).fourierInv_fourier_eq hi (hc.continuousAt (x := -e))
  rw [Real.fourierInv_eq_fourier_neg,neg_neg,eqF,Real.fourier_real_eq_integral_exp_smul] at inv
  have he : evenDamping a (-e) = evenDamping a e := by simp [evenDamping]
  rw [he] at inv
  rw [cauchyMeasure_of_scale_ne_zero 0 ha, integral_withDensity_eq_integral_toReal_smul₀]
  · refine (integral_congr_ae ?_).trans inv
    filter_upwards [] with u
    rw [cauchyPDF_def,ENNReal.toReal_ofReal (cauchyPDF_pos 0 ha u).le,Complex.real_smul,smul_eq_mul]
    exact mul_comm _ _
  · exact (measurable_cauchyPDF _ _).aemeasurable
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private theorem energy_add (u v e : ℝ) :
    energyCharacter (u+v) e = energyCharacter u e*energyCharacter v e := by
  unfold energyCharacter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem cauchy_integral_density (t : ℝ) (a : ℝ≥0) (ha : a≠0) (g : ℝ → ℂ) :
    (∫ u, g u ∂(cauchyMeasure t a)) = ∫ u, (cauchyPDFReal t a u:ℂ)*g u := by
  rw [cauchyMeasure_of_scale_ne_zero t ha,integral_withDensity_eq_integral_toReal_smul₀]
  · apply integral_congr_ae
    filter_upwards [] with u
    rw [cauchyPDF_def,ENNReal.toReal_ofReal (cauchyPDF_pos t ha u).le,Complex.real_smul]
  · exact (measurable_cauchyPDF _ _).aemeasurable
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-- The characteristic integral of Mathlib’s actual Cauchy probability, including the Dirac case. -/
theorem cauchy_character (a : ℝ≥0) (t e : ℝ) :
    (∫ u, energyCharacter u e ∂(cauchyMeasure t a)) = energyCharacter t e*evenDamping a e := by
  by_cases ha : a = 0
  · subst a
    rw [cauchyMeasure_zero_scale,integral_dirac]
    · simp [evenDamping]
  rw [cauchy_integral_density t a ha,← cauchy_character_zero a ha,cauchy_integral_density 0 a ha,← integral_const_mul]
  rw [← integral_add_right_eq_self (fun u : ℝ => (cauchyPDFReal t a u:ℂ)*energyCharacter u e) t]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [energy_add,cauchyPDFReal_def t a (u+t),cauchyPDFReal_def 0 a u,add_sub_cancel_right,sub_zero]
  ring

theorem evenDamping_frequency {s : unitInterval} (hs : (s:ℝ)≠0) (a : ℝ) :
    evenDamping a (frequency s) = ComplexTime.kernel (a:ℂ) s := by
  have he : -2*Real.pi*a*frequency s = a*Real.log (s:ℝ) := by
    unfold frequency
    field_simp [Real.pi_ne_zero]
  rw [evenDamping,abs_of_nonneg (frequency_nonneg s),he,ComplexTime.kernel,ite_eq_right hs,Complex.ofReal_mul]

theorem node_average (s : unitInterval) (d : ℝ) (a : ℝ≥0) (t : ℝ) :
    (∫ u : ℝ, ComplexTime.kernel ((d:ℂ)+(u:ℂ)*Complex.I) s ∂(cauchyMeasure t a)) =
      ComplexTime.kernel ((((a:ℝ)+d:ℝ):ℂ)+(t:ℂ)*Complex.I) s := by
  simp_rw [splitKernel]
  rw [integral_mul_const,cauchy_character]
  by_cases hs : (s:ℝ) = 0
  · simp [ComplexTime.kernel,hs]
  rw [evenDamping_frequency hs,Complex.ofReal_add,ComplexTime.kernel_add,mul_assoc]


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.Poisson
