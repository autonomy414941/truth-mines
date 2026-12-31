module

public import TruthMines.Core.Probability.Martingale.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# One-step characteristic comparison for Lévy's characterization

The actual conditional first and second moments give a quantitative
characteristic-function comparison against a Gaussian step, with a
bounded adapted complex multiplier. The full partition limit and
conditional law are derived in the following modules.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.Martingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem bounded_smul_integrable {g : Ω → ℝ} {G : Ω → ℂ}
    (hg : Integrable g μ) (hG : AEStronglyMeasurable G μ) (hb : ∀ ω, ‖G ω‖ ≤ 1) :
    Integrable (fun ω ↦ g ω • G ω) μ := by
  refine hg.norm.mono' (hg.aestronglyMeasurable.smul hG) (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg _)).trans_eq (mul_one _)

private theorem bounded_complex_integrable {G : Ω → ℂ}
    (hG : AEStronglyMeasurable G μ) (hb : ∀ ω, ‖G ω‖ ≤ 1) : Integrable G μ :=
  (integrable_const (1 : ℝ)).mono' hG (Eventually.of_forall hb)

/-- One conditional characteristic step, allowing an arbitrary bounded
complex past multiplier and integrating over an arbitrary past event. -/
theorem characteristic_step_of_remainder_bound {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {D : Ω → ℝ} {G : Ω → ℂ} (hD : Integrable D μ)
    (hD2 : Integrable (fun ω ↦ D ω ^ 2) μ) {B : Ω → ℝ} (hB : Integrable B μ)
    (hG : StronglyMeasurable[m] G) (hGb : ∀ ω, ‖G ω‖ ≤ 1)
    (hMean : μ[D | m] =ᵐ[μ] (0 : Ω → ℝ))
    {d : ℝ} (hd : 0 ≤ d) (hVar : μ[(fun ω ↦ D ω ^ 2) | m] =ᵐ[μ] (fun _ ↦ d))
    {A : Set Ω} (hA : MeasurableSet[m] A) (u : ℝ)
    (hRb : ∀ ω, ‖BoundedContinuousFunction.innerProbChar u (D ω) -
      (1 + (u * D ω : ℝ) * Complex.I - ((u*D ω)^2/2 : ℝ))‖ ≤ B ω) :
    ‖(∫ ω in A, G ω * BoundedContinuousFunction.innerProbChar u (D ω) ∂μ) -
      (Real.exp (-(u^2*d/2)) : ℝ) • (∫ ω in A, G ω ∂μ)‖ ≤
      (∫ ω, B ω ∂μ) +
      (Real.exp 1+2) * (u^2*d/2)^2 := by
  let _ : MeasurableSpace Ω := mΩ
  let X : Ω → ℂ := fun ω ↦ G ω * BoundedContinuousFunction.innerProbChar u (D ω)
  let R : Ω → ℂ := fun ω ↦ BoundedContinuousFunction.innerProbChar u (D ω) -
    (1 + (u * D ω : ℝ) * Complex.I - ((u*D ω)^2/2 : ℝ))
  let p := u^2*d/2
  let L : ℂ := ∫ ω in A, G ω ∂μ
  have hAm : @MeasurableSet Ω mΩ A := hm A hA
  have hGm : AEStronglyMeasurable[mΩ] G μ := (hG.mono hm).aestronglyMeasurable
  have hGi := bounded_complex_integrable hGm hGb
  have hlin := setIntegral_smul_of_condExp_const hm hD hG hMean hGb hA
  change (∫ ω in A, D ω • G ω ∂μ) = (0 : ℝ) • ∫ ω in A, G ω ∂μ at hlin
  rw [zero_smul] at hlin
  have hquad := setIntegral_smul_of_condExp_const hm hD2 hG hVar hGb hA
  have hiLin := bounded_smul_integrable hD hGm hGb
  have hiQuad := bounded_smul_integrable hD2 hGm hGb
  have hBnonneg (ω : Ω) : 0 ≤ B ω := (norm_nonneg _).trans (hRb ω)
  have hRnorm (ω : Ω) : ‖G ω * R ω‖ ≤ B ω := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖R ω‖ := mul_le_mul_of_nonneg_right (hGb ω) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul, R] using hRb ω
  have hRi : Integrable (fun ω ↦ G ω * R ω) μ := by
    refine hB.mono' ?_ (Eventually.of_forall hRnorm)
    have hDm : AEStronglyMeasurable[mΩ] D μ := hD.aestronglyMeasurable
    unfold R
    simp_rw [innerProbChar_real_apply]
    fun_prop
  have hpoly (ω : Ω) : X ω =
      (G ω + ((u : ℂ) * Complex.I) * (D ω • G ω) - ((u^2/2 : ℝ) : ℂ) * (D ω^2 • G ω)) +
        G ω * R ω := by
    unfold X R
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hX : (∫ ω in A, X ω ∂μ) = (1 - (p : ℂ))*L + ∫ ω in A, G ω * R ω ∂μ := by
    simp_rw [hpoly]
    have hli : Integrable (fun ω ↦ ((u : ℂ) * Complex.I) * (D ω • G ω)) μ := hiLin.const_mul _
    have hqi : Integrable (fun ω ↦ ((u^2/2 : ℝ) : ℂ) * (D ω^2 • G ω)) μ := hiQuad.const_mul _
    have hsum : Integrable (fun ω ↦ G ω + ((u : ℂ) * Complex.I) * (D ω • G ω)) μ := hGi.add hli
    have hsub : Integrable (fun ω ↦ G ω + ((u : ℂ) * Complex.I) * (D ω • G ω) -
        ((u^2/2 : ℝ) : ℂ) * (D ω^2 • G ω)) μ := hsum.sub hqi
    rw [integral_add hsub.integrableOn hRi.integrableOn, integral_sub hsum.integrableOn hqi.integrableOn,
      integral_add hGi.integrableOn hli.integrableOn, integral_const_mul, integral_const_mul, hlin, hquad]
    simp only [mul_zero, add_zero, Complex.real_smul]
    dsimp only [p, L]
    push_cast
    ring
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hL : ‖L‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    exact ((integral_mono hGi.norm.integrableOn (integrable_const 1).integrableOn hGb).trans (by simp))
  have hRint : ‖∫ ω in A, G ω * R ω ∂μ‖ ≤ ∫ ω, B ω ∂μ := by
    have hh := integral_mono (hRi.norm.integrableOn (s := A)) (hB.integrableOn (s := A)) hRnorm
    exact (norm_integral_le_integral_norm _).trans
      (hh.trans (setIntegral_le_integral hB (Eventually.of_forall hBnonneg)))
  change ‖(∫ ω in A, X ω ∂μ) - Real.exp (-p) • L‖ ≤ _
  rw [hX, Complex.real_smul]
  have he : (1 - (p : ℂ))*L + (∫ ω in A, G ω * R ω ∂μ) - (Real.exp (-p) : ℂ)*L =
      (∫ ω in A, G ω * R ω ∂μ) + (((1-p-Real.exp (-p) : ℝ) : ℂ))*L := by
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add hRint ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact ((mul_le_mul_of_nonneg_left hL (abs_nonneg _)).trans_eq (mul_one _)).trans
    (gaussianStep_taylor hp)

/-- Cubic-error specialization of the one-step comparison. -/
theorem characteristic_step {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {D : Ω → ℝ} {G : Ω → ℂ} (hD : Integrable D μ)
    (hD2 : Integrable (fun ω ↦ D ω ^ 2) μ) (hD3 : Integrable (fun ω ↦ |D ω| ^ 3) μ)
    (hG : StronglyMeasurable[m] G) (hGb : ∀ ω, ‖G ω‖ ≤ 1)
    (hMean : μ[D | m] =ᵐ[μ] (0 : Ω → ℝ))
    {d : ℝ} (hd : 0 ≤ d) (hVar : μ[(fun ω ↦ D ω ^ 2) | m] =ᵐ[μ] (fun _ ↦ d))
    {A : Set Ω} (hA : MeasurableSet[m] A) (u : ℝ) :
    ‖(∫ ω in A, G ω * BoundedContinuousFunction.innerProbChar u (D ω) ∂μ) -
      (Real.exp (-(u^2*d/2)) : ℝ) • (∫ ω in A, G ω ∂μ)‖ ≤
      (Real.exp 1+4) * |u|^3 * (∫ ω, |D ω|^3 ∂μ) +
      (Real.exp 1+2) * (u^2*d/2)^2 := by
  let _ : MeasurableSpace Ω := mΩ
  have h := characteristic_step_of_remainder_bound hm hD hD2
    (hD3.const_mul ((Real.exp 1+4)*|u|^3)) hG hGb hMean hd hVar hA u
    (fun ω ↦ by simpa only [abs_mul, mul_pow, mul_assoc] using characteristicPhase_taylor u (D ω))
  simpa only [integral_const_mul] using h

end TruthMines.Core.Probability.Martingale
