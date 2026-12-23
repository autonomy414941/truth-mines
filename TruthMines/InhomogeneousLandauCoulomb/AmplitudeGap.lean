import TruthMines.InhomogeneousLandauCoulomb.ProfileAmplitude
import TruthMines.InhomogeneousLandauCoulomb.WeightAmplitude

/-!
# A uniform amplitude gap for self-similar profiles

Let `f(t,x,v) = (-t)⁻¹ g(x/(-t)^{1+b}, v/(-t)^b)` solve the inhomogeneous Landau--Coulomb equation
for `t < 0`, with `g > 0`. In these units `sup f(t) ≥ 1/(-t)` is the trivial lower bound for the
blow-up rate, so `sup g ≥ 1`. We show `sup g > 401/400` for every `b`, for profiles with bounded
potential and velocity decay `(1+|w|)^{-k}`, `k > 2`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

open Weight

/-- A positive self-similar profile with `b > 0` and bounded potential has `b < 1/2`. -/
theorem selfSimilar_lt_half {b : ℝ} (hb : 0 < b) {g : V → V → ℝ} (hg : ∀ y w, 0 < g y w)
    (hf : IsClassicalSolutionOn (Iio 0) (selfSimilar b g)) {M : ℝ}
    (hM : ∀ y w, potential (g y) w ≤ M) : b < 1 / 2 := by
  by_contra hle
  push Not at hle
  obtain ⟨c, hc, hlow⟩ := selfSimilar_lower_bound hb hg hf hM
  have hself : selfSimilar b g (-1) 0 = g 0 := by funext v; simp [selfSimilar]
  have h1 := hf.integrable (-1) (by simp) 0 0
  rw [hself] at h1
  refine not_integrable_tail (k := -1) hb (by linarith) one_pos hc
    ((h1.const_mul (4 * Real.pi)).mono' ?_ (ae_of_all _ fun w => ?_))
  · have : Measurable fun w : V => ‖w‖ ^ (-1 : ℝ) * (c / (1 + ‖w‖ ^ (1 / b))) := by fun_prop
    exact this.aestronglyMeasurable
  · have h2 := hlow 0 w
    rw [norm_zero, Real.zero_rpow (by positivity), add_zero] at h2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg_one]
    calc ‖w‖⁻¹ * (c / (1 + ‖w‖ ^ (1 / b))) ≤ ‖w‖⁻¹ * g 0 w := by gcongr
      _ = _ := by
        have := Real.pi_pos
        simp only [zero_sub, norm_neg, mul_inv]
        field_simp

/-- **Amplitude gap for `b < 1/2`.** -/
theorem selfSimilar_amplitude_gap_of_lt {b : ℝ} (hb : b < 1 / 2) {g : V → V → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (hpos : ∀ y w, 0 < g y w)
    (hf : IsClassicalSolutionOn (Iio 0) (selfSimilar b g)) {k : ℝ} (hk : 2 < k)
    (hdec : ∀ y, Decays k (g y))
    (hint : Integrable (fun z : V × V => g z.1 z.2 ^ 7) ((volume : Measure V).prod volume))
    (hintQ : Integrable (fun z : V × V => collision (g z.1) z.2 * g z.1 z.2 ^ 6)
      ((volume : Measure V).prod volume)) :
    ∃ y w, 401 / 400 < g y w := by
  by_contra hcon
  push Not at hcon
  set π2 := (volume : Measure V).prod (volume : Measure V) with hπ
  have hlt : ∀ y w, g y w < scale := fun y w => (hcon y w).trans_lt (by norm_num [scale])
  have hgc : Continuous fun z : V × V => g z.1 z.2 := hg.continuous
  have hbig : 0 ≤ big := by norm_num [big]
  have hβs : ContDiff ℝ 1 fun z : V × V => beta (g z.1 z.2) :=
    (flat_beta.smooth.of_le (by norm_num)).comp_contDiff hg fun z =>
      ⟨hpos z.1 z.2, hlt z.1 z.2⟩
  have hβ1c : Continuous fun z : V × V => beta1 (g z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun z =>
      (flat_beta.d2 _ (hpos z.1 z.2) (hlt z.1 z.2)).continuousAt.comp
        (f := fun z : V × V => g z.1 z.2) hgc.continuousAt
  have hγc : Continuous fun z : V × V => gam (g z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun z =>
      (flat_gam.d1 _ (hpos z.1 z.2) (hlt z.1 z.2)).continuousAt.comp
        (f := fun z : V × V => g z.1 z.2) hgc.continuousAt
  -- integrability
  have b0 : ∀ z : V × V, 0 ≤ beta1 (g z.1 z.2) := fun z => (beta1_pos (hpos _ _) (hcon _ _)).le
  have iβ : Integrable (fun z : V × V => beta (g z.1 z.2)) π2 := by
    refine (hint.const_mul big).mono' hβs.continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (beta_pos (hpos _ _) (hcon _ _))]
    exact beta_le (hpos _ _) (hcon _ _)
  have iβ1 : Integrable (fun z : V × V => g z.1 z.2 * beta1 (g z.1 z.2)) π2 := by
    refine (hint.const_mul big).mono' (hgc.mul hβ1c).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpos _ _).le (b0 z))]
    calc _ ≤ g z.1 z.2 * (big * g z.1 z.2 ^ 6) :=
          mul_le_mul_of_nonneg_left (beta1_le (hpos _ _) (hcon _ _)) (hpos _ _).le
      _ = _ := by ring
  have iQ : Integrable (fun z : V × V => collision (g z.1) z.2 * beta1 (g z.1 z.2)) π2 := by
    have hm : AEStronglyMeasurable (fun z : V × V => collision (g z.1) z.2) π2 := by
      have h1 := hintQ.aestronglyMeasurable.mul
        (((hgc.pow 6).inv₀ fun z => (pow_pos (hpos z.1 z.2) 6).ne').aestronglyMeasurable (μ := π2))
      refine h1.congr (ae_of_all _ fun z => ?_)
      have := (hpos z.1 z.2).ne'
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
      field_simp
    refine (hintQ.abs.const_mul big).mono' (hm.mul hβ1c.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (b0 z),
      abs_of_nonneg (pow_nonneg (hpos z.1 z.2).le 6)]
    calc _ ≤ |collision (g z.1) z.2| * (big * g z.1 z.2 ^ 6) :=
          mul_le_mul_of_nonneg_left (beta1_le (hpos _ _) (hcon _ _)) (abs_nonneg _)
      _ = _ := by ring
  have iR : Integrable (fun z : V × V => g z.1 z.2 ^ 2 * beta1 (g z.1 z.2)
      - g z.1 z.2 * beta (g z.1 z.2) - gam (g z.1 z.2) ^ 2) π2 := by
    have hbd : ∀ {F : V × V → ℝ}, Integrable F π2 →
        Integrable (fun z : V × V => g z.1 z.2 * F z) π2 := fun {F} hF =>
      hF.bdd_mul (c := scale) hgc.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (hpos _ _)]; exact (hlt _ _).le)
    have a1 := hbd iβ1
    have a2 := hbd iβ
    have a3 : Integrable (fun z : V × V => gam (g z.1 z.2) ^ 2) π2 := by
      -- the weight inequality bounds `gam²` from below only, so use the crude bound on `gam`
      refine (hint.const_mul (64 ^ 2 * 2)).mono' (hγc.pow 2).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact gam_sq_le (hpos _ _) (hcon _ _)
    refine ((a1.sub a2).sub a3).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]; ring
  -- the identity along the similarity flow
  have hder : ∀ z : V × V, fderiv ℝ (fun z : V × V => beta (g z.1 z.2)) z (simGen b z)
      = collision (g z.1) z.2 * beta1 (g z.1 z.2) - g z.1 z.2 * beta1 (g z.1 z.2) := by
    intro z
    have h1 : fderiv ℝ (fun z : V × V => beta (g z.1 z.2)) z
        = beta1 (g z.1 z.2) • fderiv ℝ (Function.uncurry g) z := by
      have h2 : HasFDerivAt (fun z : V × V => g z.1 z.2) (fderiv ℝ (Function.uncurry g) z) z :=
        (hg.differentiable (by norm_num) z).hasFDerivAt
      exact ((flat_beta.d1 _ (hpos z.1 z.2) (hlt z.1 z.2)).comp_hasFDerivAt z h2).fderiv
    rw [h1]
    simp only [smul_apply, smul_eq_mul, selfSimilar_profile_eqn hg hf z]
    ring
  have hflow := integral_simGen (b := b) hβs iβ (by simp only [hder]; exact iQ.sub iβ1)
  simp only [hder] at hflow
  rw [integral_sub iQ iβ1] at hflow
  -- the collision inequality in every fibre
  have hfib : ∫ z : V × V, collision (g z.1) z.2 * beta1 (g z.1 z.2) ∂π2
      ≤ ∫ z : V × V, (g z.1 z.2 ^ 2 * beta1 (g z.1 z.2)
        - g z.1 z.2 * beta (g z.1 z.2) - gam (g z.1 z.2) ^ 2) ∂π2 := by
    rw [integral_prod _ iQ, integral_prod _ iR]
    refine integral_mono iQ.integral_prod_left iR.integral_prod_left fun y => ?_
    have hcr := fun w => crude (hpos y w) (hcon y w)
    exact integral_collision_weight_le hk (hdec y) (hpos y) (hlt y) flat_beta flat_gam
      (by positivity) (fun w => (hcr w).1) (fun w => (hcr w).2.1) (fun w => (hcr w).2.2.1)
      (fun w => (hcr w).2.2.2.1) (fun w => (hcr w).2.2.2.2.1) (fun w => (hcr w).2.2.2.2.2)
  -- the pointwise inequality
  have hpt : 0 ≤ ∫ z : V × V, (g z.1 z.2 * beta1 (g z.1 z.2) - 6 * beta (g z.1 z.2)
      - (g z.1 z.2 ^ 2 * beta1 (g z.1 z.2) - g z.1 z.2 * beta (g z.1 z.2)
        - gam (g z.1 z.2) ^ 2)) ∂π2 :=
    integral_nonneg fun z => weight_amplitude (hpos _ _) (hcon _ _)
  have i1 : Integrable (fun z : V × V => g z.1 z.2 * beta1 (g z.1 z.2) - 6 * beta (g z.1 z.2)) π2 :=
    iβ1.sub (iβ.const_mul 6)
  rw [integral_sub i1 iR, integral_sub iβ1 (iβ.const_mul 6), integral_const_mul] at hpt
  have hE : 0 < ∫ z : V × V, beta (g z.1 z.2) ∂π2 := by
    rw [integral_pos_iff_support_of_nonneg
      (fun z : V × V => (beta_pos (hpos z.1 z.2) (hcon z.1 z.2)).le) iβ]
    have : Function.support (fun z : V × V => beta (g z.1 z.2)) = univ :=
      eq_univ_of_forall fun z => (beta_pos (hpos z.1 z.2) (hcon z.1 z.2)).ne'
    rw [this]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  nlinarith

/-- **Uniform amplitude gap.** A positive self-similar profile with bounded potential, velocity
decay `(1+|w|)^{-k}` for some `k > 2` and the stated integrability exceeds `401/400` somewhere,
whatever the exponent `b`. The trivial bound is `sup g ≥ 1`. -/
theorem selfSimilar_amplitude_gap {b : ℝ} {g : V → V → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (hpos : ∀ y w, 0 < g y w)
    (hf : IsClassicalSolutionOn (Iio 0) (selfSimilar b g)) {M : ℝ}
    (hM : ∀ y w, potential (g y) w ≤ M) {k : ℝ} (hk : 2 < k) (hdec : ∀ y, Decays k (g y))
    (hint : Integrable (fun z : V × V => g z.1 z.2 ^ 7) ((volume : Measure V).prod volume))
    (hintQ : Integrable (fun z : V × V => collision (g z.1) z.2 * g z.1 z.2 ^ 6)
      ((volume : Measure V).prod volume)) :
    ∃ y w, 401 / 400 < g y w := by
  refine selfSimilar_amplitude_gap_of_lt ?_ hg hpos hf hk hdec hint hintQ
  rcases le_or_gt b 0 with hb | hb
  · linarith
  · exact selfSimilar_lt_half hb hpos hf hM

end TruthMines.LandauCoulomb
