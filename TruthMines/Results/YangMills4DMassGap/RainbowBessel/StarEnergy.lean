module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.DirectionalLaw
public import TruthMines.Results.YangMills4DMassGap.RainbowBessel.Turan
public import TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.FundamentalAdjoint

/-! # Exact conditional adjoint-energy identity for the actual SU(2) star

The one-link mean energy is the smooth continuation of r I₂(br)/I₁(br).
Its normalized adjoint average uses the genuine spin-one representation
and the canonical vMF probability, including the zero-staple case.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RainbowBessel

open TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

noncomputable section

open _root_.MeasureTheory ProbabilityTheory Set SU2WilsonBessel
open scoped BigOperators ProbabilityTheory

/-- Mean star energy, using the removable extension of the Bessel ratio. -/
def starEnergy (b r : ℝ) : ℝ := r * adjacentRatio 1 (b*r)

/-- The genuine spin-one character of the centred link, averaged in
the canonical Wilson one-link probability law, and divided by its dimension. -/
def starAdjointMean (b r : ℝ) (V : SUN 2) : ℝ :=
  (1/3) * ∫ g : SUN 2,
    ((CompactGraph.asRepresentation (spinDualEquiv 2).representative.matrices).character
      (g*V⁻¹)).re ∂su2VmfMeasure (b*r) V

theorem starEnergy_eq_bessel {b r : ℝ} (h : 0 < b*r) :
    starEnergy b r = r*modifiedBesselI 2 (b*r)/modifiedBesselI 1 (b*r) := by
  rw [starEnergy,adjacentRatio_eq_bessel_div 1 h]
  ring

@[simp] theorem starEnergy_zero (b : ℝ) : starEnergy b 0=0 := by simp [starEnergy]

private theorem vmf_moment_eq (x : ℝ) (V : SUN 2) (k : ℕ) :
    (∫ g : SUN 2,(halfTrace (g*V⁻¹))^k ∂su2VmfMeasure x V) =
      angularMoment 1 k x / angularMoment 1 0 x := by
  have ht : (∫ g : SUN 2,(halfTrace (g*V⁻¹))^k ∂su2VmfMeasure x V) =
      (∫ g : SUN 2,Real.exp (x*halfTrace (g*V⁻¹))*(halfTrace (g*V⁻¹))^k ∂sunHaar 2) /
        (∫ g : SUN 2,Real.exp (x*halfTrace (g*V⁻¹)) ∂sunHaar 2) := by
    unfold su2VmfMeasure
    rw [integral_tilted, ← integral_div]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [smul_eq_mul]
    ring
  rw [ht]
  rw [integral_mul_right_eq_self (μ:=sunHaar 2)
    (fun g : SUN 2 => Real.exp (x*halfTrace g)*(halfTrace g)^k) V⁻¹,
    integral_mul_right_eq_self (μ:=sunHaar 2)
      (fun g : SUN 2 => Real.exp (x*halfTrace g)) V⁻¹]
  have hnum (k : ℕ) : (∫ g : SUN 2,Real.exp (x*halfTrace g)*(halfTrace g)^k ∂sunHaar 2) =
      (2/Real.pi)*angularMoment 1 k x := by
    rw [integral_halfTrace_sunHaar (fun t=>Real.exp (x*t)*t^k) (by fun_prop)]
    congr 1
    unfold angularMoment angularWeight
    apply intervalIntegral.integral_congr
    intro θ _
    norm_num
    ring
  have hnorm : (∫ g : SUN 2,Real.exp (x*halfTrace g) ∂sunHaar 2) =
      (2/Real.pi)*angularMoment 1 0 x := by simpa using hnum 0
  rw [hnum,hnorm]
  exact mul_div_mul_left _ _ (by positivity : (2:ℝ)/Real.pi≠0)

/-- In the genuine one-link probability, the fundamental star observable
has exactly the regular Bessel-ratio expectation. -/
theorem integral_vmf_starEnergy (b r : ℝ) (V : SUN 2) :
    (∫ g : SUN 2,r*halfTrace (g*V⁻¹) ∂su2VmfMeasure (b*r) V) =
      starEnergy b r := by
  rw [integral_const_mul,show (∫ g : SUN 2,halfTrace (g*V⁻¹)
      ∂su2VmfMeasure (b*r) V) =
      angularMoment 1 1 (b*r)/angularMoment 1 0 (b*r) by
        simpa only [pow_one] using vmf_moment_eq (b*r) V 1]
  rfl

theorem starAdjointMean_eq_moment (b r : ℝ) (V : SUN 2) :
    starAdjointMean b r V =
      (1/3)*(4*(angularMoment 1 2 (b*r)/angularMoment 1 0 (b*r))-1) := by
  unfold starAdjointMean
  simp_rw [spinDualEquiv_character,Complex.ofReal_re,CenterFlux.spinCharacter_two]
  have hc : Continuous (fun g : SUN 2=>4*(halfTrace (g*V⁻¹))^2) := by
    exact continuous_const.mul ((continuous_halfTrace.comp (continuous_id.mul continuous_const)).pow _)
  rw [integral_sub (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul,
    vmf_moment_eq]

/-- Exact conditional adjoint identity, without excluding r=0 or beta=0. -/
theorem starEnergy_eq_adjointMean (b r : ℝ) (V : SUN 2) :
    starEnergy b r = (b/4)*r^2*(1-starAdjointMean b r V) := by
  rw [starAdjointMean_eq_moment,starEnergy,adjacentRatio]
  generalize hx : b*r=x
  have hM := angularMoment_zero_pos 1 x
  have h1 := angularMoment_first_recurrence 1 x
  have h2 := angularMoment_sq_add_succ 1 x
  norm_num at h1 h2
  have h3 : 3*r*angularMoment 1 1 x = b*r^2*(angularMoment 1 0 x-angularMoment 1 2 x) := by
    calc
      _ = r*(3*angularMoment 1 1 x) := by ring
      _ = r*(x*angularMoment 2 0 x) := by rw [h1]
      _ = _ := by rw [show angularMoment 2 0 x=angularMoment 1 0 x-angularMoment 1 2 x by linarith,← hx]; ring
  field_simp [hM.ne']
  linear_combination 4*h3

/-- Exact derivative of the regular star-energy profile has the global
nonnegative bound and the strict upper bound one on its physical domain. -/
theorem deriv_starEnergy_bounds {b r : ℝ} (hb : 0≤b) (hr : 0≤r) :
    0≤deriv (starEnergy b) r ∧ deriv (starEnergy b) r<1 := by
  have ha := hasDerivAt_adjacentRatio 1 (b*r)
  have hl : HasDerivAt (fun t : ℝ=>b*t) b r := by simpa using (hasDerivAt_id' r).const_mul b
  have hp := (hasDerivAt_id' r).mul (ha.comp r hl)
  change HasDerivAt (fun t=>t*adjacentRatio 1 (b*t)) _ r at hp
  have hq := (hasDerivAt_id' (b*r)).mul ha
  change HasDerivAt (fun t=>t*adjacentRatio 1 t) _ (b*r) at hq
  have he : deriv (starEnergy b) r =
      deriv (fun t=>t*adjacentRatio 1 t) (b*r) := by
    unfold starEnergy
    rw [hp.deriv,hq.deriv]
    simp only [Function.comp_apply]
    ring
  rw [he]
  exact deriv_mul_adjacentRatio_bounds 0 (mul_nonneg hb hr)

/-- Actual Creutz conditional mean in the block heat-bath singleton law.
The normalized direction at zero is the existing identity convention. -/
theorem singleton_staple_mean_energy {L : Fin 4→ℕ} [∀ μ,NeZero (L μ)]
    (hL : ∀ μ,2≤L μ) (b : ℝ) (U : GaugeConfig 2 L) (e : Link4D L) :
    (∫ g : SUN 2,(g.1*linkStapleMatrix U e).trace.re/2 ∂
      (blockHeatBathMeasure 2 b {e} U).map (fun X : GaugeConfig 2 L=>X e)) =
        starEnergy b (su2StapleScale U e) := by
  rw [su2_singleton_blockHeatBathMeasure_eq_tilted hL]
  have h (g : SUN 2) : (g.1*linkStapleMatrix U e).trace.re/2 =
      su2StapleScale U e * halfTrace (g*((su2StapleDirection U e)⁻¹)⁻¹) := by
    rw [inv_inv,su2StapleDirection_spec U e,Matrix.mul_smul,Matrix.trace_smul,
      smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change su2StapleScale U e * (g*su2StapleDirection U e).1.trace.re/2 =
      su2StapleScale U e * halfTrace (g*su2StapleDirection U e)
    unfold halfTrace
    ring
  simp_rw [h]
  exact integral_vmf_starEnergy b (su2StapleScale U e) (su2StapleDirection U e)⁻¹

end
end TruthMines.Results.YangMills4DMassGap.RainbowBessel
