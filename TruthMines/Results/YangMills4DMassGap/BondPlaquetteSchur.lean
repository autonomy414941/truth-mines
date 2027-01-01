module

public import TruthMines.Results.YangMills4DMassGap.NormalizedPlaquetteWeight
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionPositivity
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonExpectationReal
public import Mathlib.Algebra.QuadraticDiscriminant

/-! Link-plane Schur comparison with independently weakened crossing
plaquettes. This uses the existing native Osterwalder–Seiler positivity
theorem at crossing couplings b(1-t_p), not a positivity premise. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

namespace TruthMines.Results.YangMills4DMassGap

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {M : ℕ}

private theorem linkReflectPlaquette_eq_of_crossing (heven : L 0 = 2*M)
    {p : Plaquette4D L} (hp : IsCrossingPlaquette M p) : linkReflectPlaquette p = p := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  rcases hp with ⟨hμ, hx⟩
  have hs : siteReflect x = x := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp only [siteReflect, Function.update_self]
      exact zmod_neg_eq_self_of_val_zero_or_half heven hx
    · simp [siteReflect, Function.update_of_ne hi]
  change μ = 0 at hμ
  subst μ
  rw [linkReflectPlaquette_apply]
  simp [hs]

omit [∀ i, NeZero (L i)] in
private theorem linkReflection_involution (U : GaugeConfig 2 L) :
    linkReflectConfig (linkReflectConfig U) = U := by
  unfold linkReflectConfig
  rw [siteReflectConfig_timeShiftConfig, siteReflectConfig_involutive, timeShiftConfig_add,
    show (1 : ZMod (L 0)) + (-1) = 0 by ring, timeShiftConfig_zero]

/-- Exact real crossing-coupling change in the Osterwalder–Seiler form.
The omitted action constants do not affect positivity and are restored
when converting to character-normalized plaquette partitions. -/
def bondCrossAttenuation (b : ℝ) (t : CrossingPlaqSub M L → ℝ)
    (U : GaugeConfig 2 L) : ℝ :=
  Real.exp (-(b / (2 : ℝ) * ∑ p, t p * (plaquetteHolonomy U p.1).1.trace.re))

theorem continuous_bondCrossAttenuation (b : ℝ) (t : CrossingPlaqSub M L → ℝ) :
    Continuous (bondCrossAttenuation b t) :=
  Real.continuous_exp.comp ((continuous_const.mul (continuous_finsetSum _ fun p _ =>
    continuous_const.mul (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy p.1).subtype_val.matrix_trace)))).neg)

private theorem bondCrossAttenuation_gauge (b : ℝ) (t : CrossingPlaqSub M L → ℝ)
    (g : Site4D L → SUN 2) (U : GaugeConfig 2 L) :
    bondCrossAttenuation b t (gaugeTransform g U) = bondCrossAttenuation b t U := by
  simp [bondCrossAttenuation, trace_plaquetteHolonomy_gaugeTransform]

private theorem bondCrossAttenuation_reflect (heven : L 0 = 2*M)
    (b : ℝ) (t : CrossingPlaqSub M L → ℝ) (U : GaugeConfig 2 L) :
    bondCrossAttenuation b t (linkReflectConfig U) = bondCrossAttenuation b t U := by
  unfold bondCrossAttenuation
  congr 3
  exact Finset.sum_congr rfl fun p _ => by
    rw [plaquetteHolonomy_linkReflectConfig_re_trace, linkReflectPlaquette_eq_of_crossing heven p.2]

/-- Bilinear reflection form in the actual Wilson measure with the
arbitrary nonnegative crossing couplings produced by attenuation. -/
def bondPlaquettePair (b : ℝ) (t : CrossingPlaqSub M L → ℝ)
    (F G : GaugeConfig 2 L → ℝ) : ℝ :=
  wilsonExpectation 2 L b (fun U =>
    bondCrossAttenuation b t U * (F (linkReflectConfig U) * G U))

set_option maxHeartbeats 800000 in
private theorem bondPlaquettePair_symm (heven : L 0 = 2*M)
    (b : ℝ) (t : CrossingPlaqSub M L → ℝ) (F G : GaugeConfig 2 L → ℝ) :
    bondPlaquettePair b t F G = bondPlaquettePair b t G F := by
  let eqLR : GaugeConfig 2 L ≃ᵐ GaugeConfig 2 L :=
    (timeShiftConfig (1 : ZMod (L 0))).trans (siteReflectMeasurableEquiv 2 L)
  have hmp : MeasurePreserving eqLR (configHaar 2 L) (configHaar 2 L) :=
    (measurePreserving_timeShiftConfig 2 L 1).trans (measurePreserving_siteReflectConfig 2 L)
  have hcoe (U : GaugeConfig 2 L) : eqLR U = linkReflectConfig U := rfl
  have hbw (U : GaugeConfig 2 L) : boltzmannWeight b (linkReflectConfig U) = boltzmannWeight b U := by
    unfold boltzmannWeight linkReflectConfig
    rw [wilsonAction_siteReflectConfig, wilsonAction_timeShiftConfig]
  unfold bondPlaquettePair wilsonExpectation
  rw [← hmp.integral_comp' (fun U => (bondCrossAttenuation b t U *
    (F (linkReflectConfig U) * G U)) * boltzmannWeight b U)]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  rw [hcoe, bondCrossAttenuation_reflect heven, linkReflection_involution, hbw]
  ring

/-- The actual weakened bond-plane form is nonnegative on its diagonal. -/
theorem bondPlaquettePair_nonneg (heven : L 0 = 2*M) (hM : 2 ≤ M)
    {b : ℝ} (hb : 0 ≤ b) (t : CrossingPlaqSub M L → ℝ) (ht : ∀ p, t p ≤ 1)
    {F : GaugeConfig 2 L → ℝ} (hF : Continuous F)
    (hFg : ∀ g : Site4D L → SUN 2, ∀ U, F (gaugeTransform g U) = F U)
    (hFs : ∀ U V, (∀ e, IsLinkPosHalf M e → U e = V e) → F U = F V) :
    0 ≤ bondPlaquettePair b t F F := by
  let G := fun U : GaugeConfig 2 L =>
    ((bondCrossAttenuation b t U * (F (linkReflectConfig U) * F U) : ℝ) : ℂ)
  have hGc : Continuous G := Complex.continuous_ofReal.comp
    ((continuous_bondCrossAttenuation b t).mul ((hF.comp continuous_linkReflectConfig).mul hF))
  have hGg : ∀ g : Site4D L → SUN 2, ∀ U, G (gaugeTransform g U) = G U := by
    intro g U
    dsimp only [G]
    rw [bondCrossAttenuation_gauge, linkReflectConfig_gaugeTransform, hFg, hFg]
  have h := (wilsonExpectationC_linkReflect_sum_pos heven hM hb (t := t) ht
    (ι := Unit) (F := fun _ U => (F U : ℂ))
    (fun _ => Complex.continuous_ofReal.comp hF)
    (fun _ U V h => congrArg Complex.ofReal (hFs U V h))
    hGc hGg (fun U _ => by
      simp [G, bondCrossAttenuation, Complex.ofReal_mul])).2
  change 0 ≤ (wilsonExpectationC 2 L b (fun U =>
    ((bondCrossAttenuation b t U * (F (linkReflectConfig U) * F U) : ℝ) : ℂ))).re at h
  rw [wilsonExpectationC_ofReal_eq, Complex.ofReal_re] at h
  exact h

/-- Cauchy–Schwarz at independently weakened crossing couplings,
proved by positivity on actual continuous gauge-invariant half functions. -/
theorem bondPlaquettePair_sq_le (heven : L 0 = 2*M) (hM : 2 ≤ M)
    {b : ℝ} (hb : 0 ≤ b) (t : CrossingPlaqSub M L → ℝ) (ht : ∀ p, t p ≤ 1)
    {F G : GaugeConfig 2 L → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hFg : ∀ g : Site4D L → SUN 2, ∀ U, F (gaugeTransform g U) = F U)
    (hGg : ∀ g : Site4D L → SUN 2, ∀ U, G (gaugeTransform g U) = G U)
    (hFs : ∀ U V, (∀ e, IsLinkPosHalf M e → U e = V e) → F U = F V)
    (hGs : ∀ U V, (∀ e, IsLinkPosHalf M e → U e = V e) → G U = G V) :
    bondPlaquettePair b t F G ^ 2 ≤ bondPlaquettePair b t F F * bondPlaquettePair b t G G := by
  let A := bondPlaquettePair b t F F
  let B := bondPlaquettePair b t G G
  let C := bondPlaquettePair b t F G
  have hquad (r : ℝ) : 0 ≤ B * (r*r) + (-2*C) * r + A := by
    let H := fun U => F U - r * G U
    have hH := bondPlaquettePair_nonneg heven hM hb t ht
      (hF.sub (continuous_const.mul hG) : Continuous H)
      (fun g U => by dsimp [H]; rw [hFg, hGg])
      (fun U V h => by dsimp [H]; rw [hFs U V h, hGs U V h])
    let q := fun U => bondCrossAttenuation b t U
    let μ := wilsonMeasure 2 L b
    let a := fun U => q U * (F (linkReflectConfig U) * F U)
    let d := fun U => q U * (G (linkReflectConfig U) * G U)
    let e := fun U => q U * (F (linkReflectConfig U) * G U)
    let k := fun U => q U * (G (linkReflectConfig U) * F U)
    have hq := continuous_bondCrossAttenuation b t
    have hi (K₁ K₂ : GaugeConfig 2 L → ℝ) (h₁ : Continuous K₁) (h₂ : Continuous K₂) :
        Integrable (fun U => q U * (K₁ (linkReflectConfig U) * K₂ U)) μ :=
      (hq.mul ((h₁.comp continuous_linkReflectConfig).mul h₂)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have ha : Integrable a μ := hi F F hF hF
    have hd : Integrable d μ := hi G G hG hG
    have he : Integrable e μ := hi F G hF hG
    have hk : Integrable k μ := hi G F hG hF
    have hsym : (∫ U, k U ∂μ) = ∫ U, e U ∂μ := by
      unfold k e μ q
      rw [integral_wilsonMeasure, integral_wilsonMeasure]
      exact bondPlaquettePair_symm heven b t G F
    have hI : bondPlaquettePair b t H H = B*(r*r) + (-2*C)*r + A := by
      unfold bondPlaquettePair
      rw [← integral_wilsonMeasure]
      calc
        _ = ∫ U, ((a U - r*e U) - r*k U) + (r*r)*d U ∂μ := by
          apply integral_congr_ae
          filter_upwards with U
          dsimp [H, a, e, k, d, q]
          ring
        _ = _ := by
          rw [integral_add (f := fun U => a U - r*e U - r*k U)
            (g := fun U => (r*r)*d U) ((ha.sub (he.const_mul r)).sub (hk.const_mul r))
              (hd.const_mul (r*r)),
            integral_sub (f := fun U => a U - r*e U) (g := fun U => r*k U)
              (ha.sub (he.const_mul r)) (hk.const_mul r),
            integral_sub (f := a) (g := fun U => r*e U) ha (he.const_mul r),
            integral_const_mul, integral_const_mul, integral_const_mul, hsym]
          dsimp only [a, d, e, q, μ, A, B, C]
          simp only [integral_wilsonMeasure, bondPlaquettePair]
          ring
    rwa [← hI]
  have hh := discrim_le_zero hquad
  unfold discrim at hh
  change C ^ 2 ≤ A * B
  nlinarith

end TruthMines.Results.YangMills4DMassGap
