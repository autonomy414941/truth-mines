module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TruthMines.Core.Analysis.FluidKinetic.CollisionInvariant

/-!
# Maxwellian densities

`maxwellian ρ u T` is the Gaussian velocity density with mass `ρ`, mean velocity `u` and temperature
`T`. The main theorem says that, in dimension at least two, an integrable nonnegative density `f` of
positive mass that satisfies the detailed balance relation `f(v') f(w') = f(v) f(w)` for almost every
collision is almost everywhere equal to a Maxwellian. No continuity, positivity or moment assumption is
made on `f`. In dimension one collisions only exchange velocities, and every density satisfies the
relation.

The proof convolves `f` with a Gaussian. The product of two equal centred Gaussians in `(v, w)` is
invariant under collisions, so the convolution satisfies detailed balance everywhere. It is continuous
and positive, so its logarithm is a continuous collision invariant and the Boltzmann–Gronwall theorem
applies. The convolution is then undone with characteristic functions, and the Riemann–Lebesgue lemma
shows that the temperature that remains is positive.

## References

* C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Section 3.2.
* C. Villani, *A review of mathematical topics in collisional kinetic theory*, Section 1.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Filter Topology
open scoped RealInnerProductSpace Convolution

namespace TruthMines.Core.Analysis.FluidKinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Maxwellian velocity density with mass `ρ`, mean velocity `u` and temperature `T`. -/
def maxwellian (ρ : ℝ) (u : E) (T : ℝ) (v : E) : ℝ :=
  ρ / (2 * Real.pi * T) ^ (finrank ℝ E / 2 : ℝ) * Real.exp (-‖v - u‖ ^ 2 / (2 * T))

theorem maxwellian_pos {ρ : ℝ} (hρ : 0 < ρ) (u : E) {T : ℝ} (hT : 0 < T) (v : E) :
    0 < maxwellian ρ u T v := by
  unfold maxwellian
  positivity

@[fun_prop]
theorem continuous_maxwellian (ρ : ℝ) (u : E) (T : ℝ) : Continuous (maxwellian ρ u T) := by
  unfold maxwellian
  fun_prop

/-- Maxwellians satisfy detailed balance in every collision. -/
theorem maxwellian_collide (ρ : ℝ) (u : E) (T : ℝ) {ω : E} (hω : ‖ω‖ = 1) (p : E × E) :
    maxwellian ρ u T (collide ω p).1 * maxwellian ρ u T (collide ω p).2 =
      maxwellian ρ u T p.1 * maxwellian ρ u T p.2 := by
  have hshift : collide ω (p.1 - u, p.2 - u) = ((collide ω p).1 - u, (collide ω p).2 - u) := by
    have e : p.1 - u - (p.2 - u) = p.1 - p.2 := by abel
    refine Prod.ext ?_ ?_
    · simp only [collide_fst, e]
      abel
    · simp only [collide_snd, e]
      abel
  have h := norm_sq_collide hω (p.1 - u, p.2 - u)
  rw [hshift] at h
  simp only at h
  unfold maxwellian
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add, ← add_div, ← add_div,
    ← neg_add, ← neg_add, h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_exp_neg_mul_norm_sub_sq {β : ℝ} (hβ : 0 < β) (u : E) :
    Integrable fun v : E => Real.exp (-β * ‖v - u‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (β : ℂ)) (by simpa using hβ) 0 0).re
  refine (h.comp_sub_right u).congr (ae_of_all _ fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rfl

theorem integrable_maxwellian (ρ : ℝ) (u : E) {T : ℝ} (hT : 0 < T) :
    Integrable (maxwellian ρ u T) := by
  refine ((integrable_exp_neg_mul_norm_sub_sq (β := (2 * T)⁻¹) (by positivity) u).const_mul
    (ρ / (2 * Real.pi * T) ^ (finrank ℝ E / 2 : ℝ))).congr (ae_of_all _ fun v => ?_)
  simp only [maxwellian]
  congr 2
  ring

/-- The parameter `ρ` is the mass. -/
theorem integral_maxwellian (ρ : ℝ) (u : E) {T : ℝ} (hT : 0 < T) :
    ∫ v, maxwellian ρ u T v = ρ := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := (2 * T)⁻¹) (by positivity)
  have e : Real.pi / (2 * T)⁻¹ = 2 * Real.pi * T := by field_simp
  rw [e] at h
  unfold maxwellian
  rw [integral_const_mul, integral_sub_right_eq_self (fun v : E => Real.exp (-‖v‖ ^ 2 / (2 * T))) u]
  have h' : ∫ v : E, Real.exp (-‖v‖ ^ 2 / (2 * T)) = (2 * Real.pi * T) ^ (finrank ℝ E / 2 : ℝ) := by
    rw [← h]
    congr 1 with v
    congr 1
    ring
  rw [h', div_mul_cancel₀]
  positivity

/-- The Fourier integral of a shifted Gaussian. -/
theorem integral_exp_mul_cexp_inner {β : ℝ} (hβ : 0 < β) (u t : E) :
    ∫ v : E, (Real.exp (-β * ‖v - u‖ ^ 2) : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I) =
      ((∫ v : E, Real.exp (-β * ‖v - u‖ ^ 2) : ℝ) : ℂ) *
        (Complex.exp (⟪u, t⟫ * Complex.I) * Real.exp (-‖t‖ ^ 2 / (4 * β))) := by
  have key : ∀ t : E,
      ∫ v : E, (Real.exp (-β * ‖v - u‖ ^ 2) : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I) =
        (Real.pi / β : ℂ) ^ (finrank ℝ E / 2 : ℂ) *
          (Complex.exp (⟪u, t⟫ * Complex.I) * Real.exp (-‖t‖ ^ 2 / (4 * β))) := by
    intro t
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := (β : ℂ))
      (by simpa using hβ) Complex.I t
    rw [← integral_add_right_eq_self _ u]
    have e : ∀ v : E, (Real.exp (-β * ‖v + u - u‖ ^ 2) : ℂ) *
        Complex.exp (⟪v + u, t⟫ * Complex.I) = Complex.exp (⟪u, t⟫ * Complex.I) *
          Complex.exp (-(β : ℂ) * ‖v‖ ^ 2 + Complex.I * ⟪t, v⟫) := by
      intro v
      rw [add_sub_cancel_right, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
        inner_add_left, real_inner_comm t v]
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [integral_const_mul, h, Complex.I_sq, Complex.ofReal_exp]
    push_cast
    ring_nf
  have h0 := key 0
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero,
    Complex.ofReal_one, integral_complex_ofReal] at h0
  rw [key t, h0]

/-- The Fourier integral of a Maxwellian. -/
theorem integral_maxwellian_mul_cexp_inner (ρ : ℝ) (u : E) {T : ℝ} (hT : 0 < T) (t : E) :
    ∫ v : E, (maxwellian ρ u T v : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I) =
      (ρ : ℂ) * (Complex.exp (⟪u, t⟫ * Complex.I) * Real.exp (-T * ‖t‖ ^ 2 / 2)) := by
  have hβ : 0 < (2 * T)⁻¹ := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ v : E,
      maxwellian ρ u T v = c * Real.exp (-(2 * T)⁻¹ * ‖v - u‖ ^ 2) := by
    refine ⟨ρ / (2 * Real.pi * T) ^ (finrank ℝ E / 2 : ℝ), fun v => ?_⟩
    unfold maxwellian
    congr 2
    ring
  have hmass := integral_maxwellian ρ u hT
  simp_rw [hc, integral_const_mul] at hmass
  simp_rw [hc, Complex.ofReal_mul, mul_assoc, integral_const_mul]
  rw [integral_exp_mul_cexp_inner hβ, ← mul_assoc, ← Complex.ofReal_mul, hmass]
  have e : -‖t‖ ^ 2 / (4 * (2 * T)⁻¹) = -T * ‖t‖ ^ 2 / 2 := by
    field_simp
    ring
  rw [e]

/-! ### Gaussian smoothing -/

/-- Convolution of a density with the Gaussian `exp (-‖·‖²)`. -/
def gaussianSmoothing (f : E → ℝ) (v : E) : ℝ :=
  ∫ y, f y * Real.exp (-‖v - y‖ ^ 2)

theorem integrable_mul_gaussian {f : E → ℝ} (hf : Integrable f) (v : E) :
    Integrable fun y => f y * Real.exp (-‖v - y‖ ^ 2) := by
  refine hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
  nlinarith [sq_nonneg ‖v - y‖]

theorem continuous_gaussianSmoothing {f : E → ℝ} (hf : Integrable f) :
    Continuous (gaussianSmoothing f) := by
  refine continuous_of_dominated (bound := fun y => ‖f y‖)
    (fun v => (integrable_mul_gaussian hf v).aestronglyMeasurable) (fun v => ae_of_all _ fun y => ?_)
    hf.norm (ae_of_all _ fun y => by fun_prop)
  rw [norm_mul, Real.norm_eq_abs (Real.exp _), Real.abs_exp]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖v - y‖]))

theorem gaussianSmoothing_pos {f : E → ℝ} (hf : Integrable f) (h0 : 0 ≤ᵐ[volume] f)
    (hpos : 0 < ∫ v, f v) (v : E) : 0 < gaussianSmoothing f v := by
  have hnn : 0 ≤ᵐ[volume] fun y => f y * Real.exp (-‖v - y‖ ^ 2) := by
    filter_upwards [h0] with y hy
    exact mul_nonneg hy (Real.exp_nonneg _)
  rw [gaussianSmoothing, integral_pos_iff_support_of_nonneg_ae hnn (integrable_mul_gaussian hf v)]
  have hs : (Function.support fun y => f y * Real.exp (-‖v - y‖ ^ 2)) = Function.support f := by
    ext y
    simp [Real.exp_ne_zero]
  rw [hs]
  exact (integral_pos_iff_support_of_nonneg_ae h0 hf).1 hpos

theorem integrable_gaussianSmoothing {f : E → ℝ} (hf : Integrable f) :
    Integrable (gaussianSmoothing f) := by
  have hG : Integrable fun z : E => Real.exp (-‖z‖ ^ 2) := by
    simpa using integrable_exp_neg_mul_norm_sub_sq (E := E) one_pos 0
  exact hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hG

/-- Smoothing multiplies the Fourier integral by that of the Gaussian. -/
theorem integral_gaussianSmoothing_mul_cexp {f : E → ℝ} (hf : Integrable f) (t : E) :
    ∫ v, (gaussianSmoothing f v : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I) =
      (∫ v, (f v : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I)) *
        ∫ v : E, (Real.exp (-‖v‖ ^ 2) : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I) := by
  have hchar : ∀ g : E → ℝ, Integrable g →
      Integrable fun v => (g v : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I) := by
    intro g hg
    refine hg.ofReal.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun v => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hG : Integrable fun z : E => Real.exp (-‖z‖ ^ 2) := by
    simpa using integrable_exp_neg_mul_norm_sub_sq (E := E) one_pos 0
  have h := integral_convolution (ContinuousLinearMap.mul ℝ ℂ) (hchar f hf) (hchar _ hG)
  rw [ContinuousLinearMap.mul_apply'] at h
  rw [← h]
  congr 1 with v
  rw [convolution_def, gaussianSmoothing, ← integral_complex_ofReal, ← integral_mul_const]
  congr 1 with y
  rw [ContinuousLinearMap.mul_apply', mul_mul_mul_comm, ← Complex.exp_add, inner_sub_left]
  push_cast
  congr 2
  ring

/-- If `f` satisfies detailed balance for almost all velocity pairs, its smoothing satisfies it for
all of them. -/
theorem gaussianSmoothing_collide {f : E → ℝ} {ω : E} (hω : ‖ω‖ = 1)
    (h : ∀ᵐ p : E × E, f (collide ω p).1 * f (collide ω p).2 = f p.1 * f p.2) (p : E × E) :
    gaussianSmoothing f (collide ω p).1 * gaussianSmoothing f (collide ω p).2 =
      gaussianSmoothing f p.1 * gaussianSmoothing f p.2 := by
  have hprod : ∀ p : E × E, gaussianSmoothing f p.1 * gaussianSmoothing f p.2 =
      ∫ q : E × E, (f q.1 * f q.2) * Real.exp (-(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2)) := by
    intro p
    rw [gaussianSmoothing, gaussianSmoothing, ← integral_prod_mul, ← Measure.volume_eq_prod]
    congr 1 with q
    rw [neg_add, Real.exp_add]
    ring
  let e : E × E ≃ᵐ E × E := MeasurableEquiv.ofInvolutive (collide ω) (collide_collide hω)
    (measurePreserving_collide hω).measurable
  have he : MeasurePreserving e volume volume := measurePreserving_collide hω
  rw [hprod, hprod, ← he.integral_comp']
  refine integral_congr_ae ?_
  filter_upwards [h] with q hq
  change f (collide ω q).1 * f (collide ω q).2 * Real.exp (-(‖(collide ω p).1 - (collide ω q).1‖ ^ 2 +
    ‖(collide ω p).2 - (collide ω q).2‖ ^ 2)) = _
  have hsub : collide ω (p - q) = collide ω p - collide ω q := (collideLinear ω).map_sub p q
  have hen := norm_sq_collide hω (p - q)
  rw [hsub] at hen
  simp only [Prod.fst_sub, Prod.snd_sub] at hen
  rw [hq, hen]

/-! ### Detailed balance characterizes Maxwellians -/

/-- An integrable function on a nontrivial space cannot be the exponential of a function with
nonnegative quadratic part. -/
theorem neg_of_integrable_exp [Nontrivial E] {a : ℝ} {b : E} {c : ℝ}
    (h : Integrable fun v : E => Real.exp (a + ⟪b, v⟫ + c * ‖v‖ ^ 2)) : c < 0 := by
  by_contra hc
  rw [not_lt] at hc
  have h2 : Integrable fun _ : E => Real.exp a := by
    refine (h.add h.comp_neg).mono' (by fun_prop) (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    have hq : 0 ≤ c * ‖v‖ ^ 2 := by positivity
    simp only [Pi.add_apply, inner_neg_right, norm_neg]
    rcases le_total 0 ⟪b, v⟫ with hb | hb
    · have := Real.exp_le_exp.2 (show a ≤ a + ⟪b, v⟫ + c * ‖v‖ ^ 2 by linarith)
      linarith [Real.exp_pos (a + -⟪b, v⟫ + c * ‖v‖ ^ 2)]
    · have := Real.exp_le_exp.2 (show a ≤ a + -⟪b, v⟫ + c * ‖v‖ ^ 2 by linarith)
      linarith [Real.exp_pos (a + ⟪b, v⟫ + c * ‖v‖ ^ 2)]
  have : NoncompactSpace E := NormedSpace.noncompactSpace ℝ E
  rcases integrable_const_iff.1 h2 with h3 | h3
  · exact (Real.exp_pos a).ne' h3
  · exact (measure_lt_top (volume : Measure E) Set.univ).ne
      (measure_univ_of_isAddLeftInvariant _)

/-- Detailed balance at almost every collision makes the Gaussian smoothing a Gaussian. -/
theorem exists_gaussianSmoothing_eq (hd : 2 ≤ finrank ℝ E) {f : E → ℝ} (hf : Integrable f)
    (h0 : 0 ≤ᵐ[volume] f) (hpos : 0 < ∫ v, f v)
    (h : ∀ᵐ x ∂collisionMeasure E,
      f (scatter x).1.1 * f (scatter x).1.2 = f x.1.1 * f x.1.2) :
    ∃ (A β : ℝ) (u : E), 0 < β ∧
      ∀ v, gaussianSmoothing f v = A * Real.exp (-β * ‖v - u‖ ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hc := continuous_gaussianSmoothing hf
  have hp := gaussianSmoothing_pos hf h0 hpos
  have hdense := Measure.dense_of_ae (ae_apse_of_ae_collision h)
  have hall : ∀ (ω : sphere (0 : E) 1) (p : E × E),
      gaussianSmoothing f (collide (ω : E) p).1 * gaussianSmoothing f (collide (ω : E) p).2 =
        gaussianSmoothing f p.1 * gaussianSmoothing f p.2 := by
    intro ω p
    have hcol : Continuous fun ω : sphere (0 : E) 1 => collide (ω : E) p :=
      continuous_collide.comp (continuous_const.prodMk continuous_subtype_val)
    have hclosed : IsClosed {ω : sphere (0 : E) 1 |
        gaussianSmoothing f (collide (ω : E) p).1 * gaussianSmoothing f (collide (ω : E) p).2 =
          gaussianSmoothing f p.1 * gaussianSmoothing f p.2} :=
      isClosed_eq ((hc.comp (continuous_fst.comp hcol)).mul
        (hc.comp (continuous_snd.comp hcol))) continuous_const
    exact hclosed.closure_subset_iff.2
      (fun ω' hω' => gaussianSmoothing_collide (by simp) hω' p) (hdense ω)
  have hinv : IsCollisionInvariant fun v => Real.log (gaussianSmoothing f v) := by
    intro ω hω p
    simp only
    rw [← Real.log_mul (hp _).ne' (hp _).ne', ← Real.log_mul (hp _).ne' (hp _).ne',
      hall ⟨ω, by simpa using hω⟩ p]
  obtain ⟨a, b, c, habc⟩ := (isCollisionInvariant_iff hd (hc.log fun v => (hp v).ne')).1 hinv
  have hexp : ∀ v, gaussianSmoothing f v = Real.exp (a + ⟪b, v⟫ + c * ‖v‖ ^ 2) := fun v => by
    rw [← habc v, Real.exp_log (hp v)]
  have hcneg : c < 0 :=
    neg_of_integrable_exp ((integrable_gaussianSmoothing hf).congr (ae_of_all _ hexp))
  refine ⟨Real.exp (a - ‖b‖ ^ 2 / (4 * c)), -c, (-(2 * c)⁻¹) • b, neg_pos.2 hcneg, fun v => ?_⟩
  rw [hexp v, ← Real.exp_add, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_comm v b]
  have hc0 : c ≠ 0 := hcneg.ne
  congr 1
  field_simp
  ring

/-- Two integrable nonnegative densities with the same Fourier integral agree almost everywhere. -/
theorem ae_eq_of_integral_mul_cexp_inner_eq {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hf0 : 0 ≤ᵐ[volume] f) (hg0 : 0 ≤ᵐ[volume] g)
    (h : ∀ t : E, ∫ v, (f v : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I) =
      ∫ v, (g v : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I)) : f =ᵐ[volume] g := by
  have hchar : ∀ k : E → ℝ, Integrable k → 0 ≤ᵐ[volume] k → ∀ t : E,
      charFun (volume.withDensity fun v => ENNReal.ofReal (k v)) t =
        ∫ v, (k v : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I) := by
    intro k hk hk0 t
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀
      hk.aestronglyMeasurable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hk0] with v hv
    rw [ENNReal.toReal_ofReal hv, Complex.real_smul]
  have hfin : ∀ k : E → ℝ, Integrable k →
      IsFiniteMeasure (volume.withDensity fun v => ENNReal.ofReal (k v)) := fun k hk =>
    isFiniteMeasure_withDensity_ofReal hk.2
  have := hfin f hf
  have := hfin g hg
  have hμ : (volume.withDensity fun v => ENNReal.ofReal (f v)) =
      volume.withDensity fun v => ENNReal.ofReal (g v) := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [hchar f hf hf0, hchar g hg hg0, h t]
  have hae := (withDensity_eq_iff_of_sigmaFinite
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal).1 hμ
  filter_upwards [hae, hf0, hg0] with v hv h1 h2
  exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).1 hv

/-- **Characterization of Maxwellians by detailed balance.** In dimension at least two, an
integrable nonnegative density of positive mass with `f(v') f(w') = f(v) f(w)` for almost every
collision is almost everywhere equal to a Maxwellian of the same mass. -/
theorem exists_ae_eq_maxwellian (hd : 2 ≤ finrank ℝ E) {f : E → ℝ} (hf : Integrable f)
    (h0 : 0 ≤ᵐ[volume] f) (hpos : 0 < ∫ v, f v)
    (h : ∀ᵐ x ∂collisionMeasure E,
      f (scatter x).1.1 * f (scatter x).1.2 = f x.1.1 * f x.1.2) :
    ∃ (u : E) (T : ℝ), 0 < T ∧ f =ᵐ[volume] maxwellian (∫ v, f v) u T := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨A, β, u, hβ, hS⟩ := exists_gaussianSmoothing_eq hd hf h0 hpos h
  set T : ℝ := (β⁻¹ - 1) / 2 with hT
  set ρ : ℝ := ∫ v, f v with hρ
  set K₁ : ℝ := ∫ v : E, Real.exp (-1 * ‖v - 0‖ ^ 2) with hK₁
  have hK₁pos : 0 < K₁ := integral_exp_pos (integrable_exp_neg_mul_norm_sub_sq one_pos 0)
  have hmul : ∀ t : E, (∫ v, (f v : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I)) *
      (K₁ * Real.exp (-‖t‖ ^ 2 / 4)) =
        (A * ∫ v : E, Real.exp (-β * ‖v - u‖ ^ 2) : ℝ) *
          (Complex.exp (⟪u, t⟫ * Complex.I) * Real.exp (-‖t‖ ^ 2 / (4 * β))) := by
    intro t
    have h1 := integral_gaussianSmoothing_mul_cexp hf t
    have h2 := integral_exp_mul_cexp_inner (E := E) one_pos 0 t
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      mul_one] at h2
    have e : ∀ v : E, -1 * ‖v - 0‖ ^ 2 = -‖v‖ ^ 2 := fun v => by rw [sub_zero]; ring
    simp_rw [e] at h2 hK₁
    rw [h2, ← hK₁] at h1
    rw [← h1]
    simp_rw [hS, Complex.ofReal_mul, mul_assoc, integral_const_mul]
    rw [integral_exp_mul_cexp_inner hβ]
  have hzero := hmul 0
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero,
    Complex.ofReal_one, integral_complex_ofReal] at hzero
  rw [← hρ] at hzero
  have hfour : ∀ t : E, ∫ v, (f v : ℂ) * Complex.exp (⟪v, t⟫ * Complex.I) =
      (ρ : ℂ) * (Complex.exp (⟪u, t⟫ * Complex.I) * Real.exp (-T * ‖t‖ ^ 2 / 2)) := by
    intro t
    have hne : (K₁ * Real.exp (-‖t‖ ^ 2 / 4) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hK₁pos (Real.exp_pos _)).ne'
    refine mul_right_cancel₀ hne ?_
    rw [hmul t, ← hzero]
    have e : Real.exp (-‖t‖ ^ 2 / (4 * β)) =
        Real.exp (-T * ‖t‖ ^ 2 / 2) * Real.exp (-‖t‖ ^ 2 / 4) := by
      rw [← Real.exp_add, hT]
      congr 1
      field_simp
      ring
    rw [e]
    push_cast
    ring
  have hTpos : 0 < T := by
    by_contra hTn
    rw [not_lt] at hTn
    have hRL := tendsto_integral_exp_inner_smul_cocompact (V := E) fun v => (f v : ℂ)
    have hev := (Metric.tendsto_nhds.1 hRL ρ hpos).exists
    obtain ⟨w, hw⟩ := hev
    have hval : ∫ v, Real.fourierChar (-⟪v, w⟫) • (f v : ℂ) =
        ∫ v, (f v : ℂ) * Complex.exp (⟪v, (-(2 * Real.pi)) • w⟫ * Complex.I) := by
      congr 1 with v
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm, real_inner_smul_right]
      congr 2
      push_cast
      ring
    rw [hval, hfour, dist_zero_right, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      Real.norm_of_nonneg (Real.exp_nonneg _)] at hw
    have h1 : 1 ≤ Real.exp (-T * ‖(-(2 * Real.pi)) • w‖ ^ 2 / 2) := by
      rw [Real.one_le_exp_iff]
      have : 0 ≤ -T * ‖(-(2 * Real.pi)) • w‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    nlinarith
  refine ⟨u, T, hTpos, ae_eq_of_integral_mul_cexp_inner_eq hf (integrable_maxwellian _ _ hTpos) h0
    (ae_of_all _ fun v => (maxwellian_pos hpos u hTpos v).le) fun t => ?_⟩
  rw [hfour, integral_maxwellian_mul_cexp_inner ρ u hTpos]

end TruthMines.Core.Analysis.FluidKinetic
