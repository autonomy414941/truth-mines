module

public import TruthMines.Results.YangMills4DMassGap.RainbowBessel.StarEnergy
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.Duality

/-! # Exact Wilson star integration by parts

The sphere identity is obtained from the previously proved angular moment
recurrence, equivalently the adjoint-energy identity. No positive
concentration or nonzero-staple restriction is needed. The factor 18
is for the actual average over all elementary plaquettes, also on a
rectangular (not necessarily permutation-symmetric) periodic box.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RenyiAngle

open TruthMines.Core.MeasureTheory.GaugeTheory RainbowBessel SU2WilsonBessel
open _root_.MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped BigOperators ProbabilityTheory Matrix

noncomputable section

/-- Actual one-link trace coordinate, with the full oriented staple. -/
def stapleTrace {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) (U : GaugeConfig 2 L) : ℝ :=
  ((U e).1 * linkStapleMatrix U e).trace.re / 2

/-- Squared transverse spherical gradient of the actual trace coordinate. -/
def stapleTransverse {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) (U : GaugeConfig 2 L) : ℝ :=
  (su2StapleScale U e)^2 - (stapleTrace e U)^2

private theorem continuous_stapleTrace {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) : Continuous (stapleTrace e : GaugeConfig 2 L → ℝ) := by
  unfold stapleTrace
  exact (Complex.continuous_re.comp
    (((continuous_subtype_val.comp (continuous_apply e)).mul
      (continuous_linkStapleMatrix e)).matrix_trace)).div_const _

private theorem continuous_scale {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) : Continuous (fun U : GaugeConfig 2 L => su2StapleScale U e) := by
  unfold su2StapleScale
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
    (continuous_linkStapleMatrix e).matrix_det)

private theorem continuous_stapleTransverse {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) : Continuous (stapleTransverse e : GaugeConfig 2 L → ℝ) :=
  ((continuous_scale e).pow 2).sub ((continuous_stapleTrace e).pow 2)

private theorem continuous_starEnergy_comp {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) (e : Link4D L) :
    Continuous (fun U : GaugeConfig 2 L => starEnergy b (su2StapleScale U e)) := by
  have h : Continuous (adjacentRatio 1) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_adjacentRatio 1 x).continuousAt
  exact (continuous_scale e).mul (h.comp (continuous_const.mul (continuous_scale e)))

private theorem stapleTrace_update {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) (e : Link4D L) (g : SUN 2) :
    stapleTrace e (Function.update U e g) =
      su2StapleScale U e * halfTrace (g * su2StapleDirection U e) := by
  unfold stapleTrace
  rw [Function.update_self, linkStapleMatrix_update_eq_self hL,
    su2StapleDirection_spec U e, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change su2StapleScale U e * (g * su2StapleDirection U e).1.trace.re / 2 = _
  unfold halfTrace
  ring

private theorem scale_update {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) (e : Link4D L) (g : SUN 2) :
    su2StapleScale (Function.update U e g) e = su2StapleScale U e := by
  unfold su2StapleScale
  rw [linkStapleMatrix_update_eq_self hL]

/-- Exact S³ integration by parts in the canonical one-link vMF law.
The adjoint identity uses the true spin-one character
(\chi_2(g)=4\operatorname{tr}_{1/2}(g)^2-1). -/
theorem integral_star_sphere_identity (b r : ℝ) (V : SUN 2) :
    (∫ g : SUN 2, (3 * (r * halfTrace (g * V⁻¹)) -
      b * (r^2 - (r * halfTrace (g * V⁻¹))^2)) ∂su2VmfMeasure (b*r) V) = 0 := by
  let ν := su2VmfMeasure (b*r) V
  let f : SUN 2 → ℝ := fun g => halfTrace (g*V⁻¹)
  have hf : Continuous f := continuous_halfTrace.comp (continuous_id.mul continuous_const)
  have hfi : Integrable f ν := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hqi : Integrable (fun g => f g ^ 2) ν :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hchar : starAdjointMean b r V = (1/3) * (4 * (∫ g, (f g)^2 ∂ν) - 1) := by
    unfold starAdjointMean
    simp_rw [spinDualEquiv_character, Complex.ofReal_re, CenterFlux.spinCharacter_two]
    change _ * (∫ g, 4 * f g ^ 2 - 1 ∂ν) = _
    rw [integral_sub (hqi.const_mul 4) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have hm : r * (∫ g, f g ∂ν) = starEnergy b r := by
    rw [← integral_const_mul]
    exact integral_vmf_starEnergy b r V
  have h := starEnergy_eq_adjointMean b r V
  rw [hchar, ← hm] at h
  change (∫ g, 3 * (r*f g) - b*(r^2-(r*f g)^2) ∂ν) = 0
  simp_rw [show ∀ g, (r*f g)^2 = r^2 * (f g)^2 by intro; ring]
  rw [integral_sub ((hfi.const_mul r).const_mul 3)
      (((integrable_const _).sub (hqi.const_mul (r^2))).const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (integrable_const _) (hqi.const_mul (r^2)),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  linear_combination 3*h

private theorem singleton_integral_eq_vmf {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (b : ℝ) (U : GaugeConfig 2 L) (e : Link4D L)
    {F : GaugeConfig 2 L → ℝ} (hF : Continuous F) :
    blockHeatBath 2 b {e} F U =
      ∫ g : SUN 2, F (Function.update U e g)
        ∂su2VmfMeasure (b * su2StapleScale U e) (su2StapleDirection U e)⁻¹ := by
  rw [← integral_blockHeatBathMeasure 2 b {e} U hF,
    ← map_update_singleton_blockHeatBathMeasure b e U,
    su2_singleton_blockHeatBathMeasure_eq_tilted hL]
  exact integral_map (measurable_update U (a := e)).aemeasurable hF.aestronglyMeasurable

/-- The actual one-link update annihilates the spherical divergence. -/
theorem singleton_star_sphere_identity {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (b : ℝ) (U : GaugeConfig 2 L) (e : Link4D L) :
    blockHeatBath 2 b {e}
      (fun X => 3 * stapleTrace e X - b * stapleTransverse e X) U = 0 := by
  rw [singleton_integral_eq_vmf hL b U e
    ((continuous_const.mul (continuous_stapleTrace e)).sub
      (continuous_const.mul (continuous_stapleTransverse e)))]
  simp_rw [stapleTransverse, scale_update hL, stapleTrace_update hL]
  simpa only [inv_inv] using integral_star_sphere_identity b
    (su2StapleScale U e) (su2StapleDirection U e)⁻¹

/-- The actual centered star-energy residual is annihilated by the one-link update. -/
theorem singleton_star_energy_identity {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (b : ℝ) (U : GaugeConfig 2 L) (e : Link4D L) :
    blockHeatBath 2 b {e}
      (fun X => stapleTrace e X - starEnergy b (su2StapleScale X e)) U = 0 := by
  rw [singleton_integral_eq_vmf hL b U e
    ((continuous_stapleTrace e).sub (continuous_starEnergy_comp b e))]
  simp_rw [scale_update hL, stapleTrace_update hL]
  have hc : Continuous (fun g : SUN 2 => su2StapleScale U e *
      halfTrace (g * su2StapleDirection U e)) :=
    continuous_const.mul (continuous_halfTrace.comp (continuous_id.mul continuous_const))
  rw [integral_sub (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _), integral_const, probReal_univ, one_smul]
  have hm := integral_vmf_starEnergy b (su2StapleScale U e) (su2StapleDirection U e)⁻¹
  simp only [inv_inv] at hm
  rw [hm, sub_self]

/-- Every slab containing the link annihilates both exact star residuals. -/
theorem block_star_identities {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (b : ℝ) (B : Finset (Link4D L)) (e : Link4D L)
    (he : e ∈ B) (U : GaugeConfig 2 L) :
    blockHeatBath 2 b B (fun X => 3*stapleTrace e X-b*stapleTransverse e X) U=0 ∧
    blockHeatBath 2 b B (fun X => stapleTrace e X-starEnergy b (su2StapleScale X e)) U=0 := by
  constructor
  · rw [← blockHeatBath_nested 2 b (Finset.singleton_subset_iff.mpr he)
      ((continuous_const.mul (continuous_stapleTrace e)).sub
        (continuous_const.mul (continuous_stapleTransverse e))) U]
    simp_rw [singleton_star_sphere_identity hL]
    exact blockHeatBath_const 2 b B 0 U
  · rw [← blockHeatBath_nested 2 b (Finset.singleton_subset_iff.mpr he)
      ((continuous_stapleTrace e).sub (continuous_starEnergy_comp b e)) U]
    simp_rw [singleton_star_energy_identity hL]
    exact blockHeatBath_const 2 b B 0 U

/-- The unconditioned actual link identity. -/
theorem integral_star_sphere_wilson {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (b : ℝ) (e : Link4D L) :
    3 * (∫ X, stapleTrace e X ∂wilsonMeasure 2 L b) =
      b * (∫ X, stapleTransverse e X ∂wilsonMeasure 2 L b) := by
  have h := integral_wilsonMeasure_blockHeatBath 2 b {e}
    ((continuous_const.mul (continuous_stapleTrace e)).sub
      (continuous_const.mul (continuous_stapleTransverse e)))
  change (∫ U, blockHeatBath 2 b {e}
    (fun X => 3*stapleTrace e X-b*stapleTransverse e X) U ∂wilsonMeasure 2 L b) = _ at h
  simp_rw [singleton_star_sphere_identity hL] at h
  rw [integral_zero, integral_sub
    ((continuous_const.mul (continuous_stapleTrace e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul (continuous_stapleTransverse e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
    integral_const_mul, integral_const_mul] at h
  linarith

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
