module

public import TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb.WeakOperator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Landau's H-theorem and Maxwellian equilibrium characterization

The entropy dissipation density of a velocity density `f : V3 → ℝ` for potential exponent `γ : ℝ`
is

`d_L^γ(f)(v, w) = a^γ(v - w) : (∇ log f(v) - ∇ log f(w))^{\otimes 2} f(v) f(w)`,

and the entropy dissipation functional is `D_L^γ(f) = ½ ∬ d_L^γ(f)(v, w) dv dw` (also defined in
`ℝ≥0∞` as `landauEntropyDissipationENN`).

## Main results

* `landauDissipationDensity_nonneg`, `landauEntropyDissipation_nonneg`: non-negativity for `f ≥ 0`
  and all `γ : ℝ`.
* `landau_h_theorem`: `⟨Q_L^γ(f, f), log f⟩ = -D_L^γ(f) ≤ 0` for positive differentiable `f`
  (note: without integrability of the dissipation density, both Bochner integrals default to `0`;
  use `landauEntropyDissipationENN` when finiteness is not assumed).
* `eq_affine_of_collinear_sub`: any `g : V3 → V3` with `g(v) - g(w) ∈ ℝ (v - w)` for all `v, w`
  is affine (`g(v) = b + c v`).
* `landauEntropyDissipationENN_eq_zero_iff`: for any `γ : ℝ` and any integrable strictly positive
  `C¹` density `f : V3 → ℝ` (no dissipation integrability assumption needed),
  `landauEntropyDissipationENN γ f = 0 ↔ f = localMaxwellian f`.
* `landauEntropyDissipation_eq_zero_iff`, `landau_equilibrium_tfae`: real-valued equilibrium
  characterization and equivalence of `⟨Q_L^γ(f, f), log f⟩ = 0`, `D_L^γ(f) = 0`,
  `D_L^γ(f) = 0` in `ℝ≥0∞`, `f = localMaxwellian f`, and
  `∃ ρ u T, 0 < ρ ∧ 0 < T ∧ f = maxwellian ρ u T`, under the additional assumption
  `Integrable (landauDissipationDensity γ f)` (without it, the Bochner integral defaults to `0` on
  divergent densities such as `anisoGaussian` at `γ = -7`).

## References

* L. D. Landau, *Die kinetische Gleichung für den Fall Coulombscher Wechselwirkung*,
  Phys. Z. Sowjetunion 10 (1936), 154–164.
* C. Villani, *A review of mathematical topics in collisional kinetic theory*, Chapter 2,
  Section 1.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set
open scoped RealInnerProductSpace ENNReal

namespace TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb

/-- Pointwise Landau entropy dissipation density
`f(v) f(w) a^γ(v - w) : (∇ log f(v) - ∇ log f(w))^{\otimes 2}`. -/
def landauDissipationDensity (γ : ℝ) (f : V3 → ℝ) (p : V3 × V3) : ℝ :=
  landauQuadForm γ (p.1 - p.2)
    (gradient (fun v => Real.log (f v)) p.1 - gradient (fun v => Real.log (f v)) p.2) *
    (f p.1 * f p.2)

/-- Real-valued Landau entropy dissipation `D_L^γ(f) = ½ ∬ d_L^γ(f)(v, w) dv dw`. -/
def landauEntropyDissipation (γ : ℝ) (f : V3 → ℝ) : ℝ :=
  2⁻¹ * ∫ p : V3 × V3, landauDissipationDensity γ f p

/-- Extended-nonnegative Landau entropy dissipation in `ℝ≥0∞`. -/
def landauEntropyDissipationENN (γ : ℝ) (f : V3 → ℝ) : ℝ≥0∞ :=
  2⁻¹ * ∫⁻ p : V3 × V3, ENNReal.ofReal (landauDissipationDensity γ f p)

/-! ### Non-negativity and the H-theorem -/

theorem landauDissipationDensity_nonneg (γ : ℝ) {f : V3 → ℝ} (hf : ∀ v, 0 ≤ f v) (p : V3 × V3) :
    0 ≤ landauDissipationDensity γ f p :=
  mul_nonneg (landauQuadForm_nonneg γ _ _) (mul_nonneg (hf p.1) (hf p.2))

theorem landauEntropyDissipation_nonneg (γ : ℝ) {f : V3 → ℝ} (hf : ∀ v, 0 ≤ f v) :
    0 ≤ landauEntropyDissipation γ f :=
  mul_nonneg (by positivity) (integral_nonneg (landauDissipationDensity_nonneg γ hf))

theorem landauEntropyDissipation_eq_toReal {γ : ℝ} {f : V3 → ℝ} (hf : ∀ v, 0 ≤ f v)
    (hint : Integrable (landauDissipationDensity γ f)) :
    landauEntropyDissipation γ f = (landauEntropyDissipationENN γ f).toReal := by
  unfold landauEntropyDissipation landauEntropyDissipationENN
  rw [ENNReal.toReal_mul,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (landauDissipationDensity_nonneg γ hf))
      hint.aestronglyMeasurable]
  norm_num

theorem landauEntropyDissipationENN_ne_top {γ : ℝ} {f : V3 → ℝ}
    (hint : Integrable (landauDissipationDensity γ f)) :
    landauEntropyDissipationENN γ f ≠ ∞ :=
  ENNReal.mul_ne_top (by simp) hint.lintegral_lt_top.ne

theorem landauWeakIntegrand_log_eq_neg_half_density {γ : ℝ} {f : V3 → ℝ}
    (hf : Differentiable ℝ f) (hpos : ∀ v, f v ≠ 0) (p : V3 × V3) :
    landauWeakIntegrand γ f (fun v => Real.log (f v)) p =
      -(2⁻¹ : ℝ) * landauDissipationDensity γ f p := by
  rw [landauWeakIntegrand_eq_log (hf p.1) (hf p.2) (hpos p.1) (hpos p.2)]
  unfold landauLogWeakIntegrand landauDissipationDensity
  rw [landauQuadForm_eq_inner]
  ring

/-- **Landau's H-theorem.** For every `γ : ℝ` and every positive differentiable density `f`,
`⟨Q_L^γ(f, f), log f⟩ = -D_L^γ(f) ≤ 0`. Without integrability of `landauDissipationDensity γ f`,
both Bochner integrals default to `0`; use `landauEntropyDissipationENN` for the extended
nonnegative quantity. -/
theorem landau_h_theorem (γ : ℝ) {f : V3 → ℝ}
    (hf : Differentiable ℝ f) (hpos : ∀ v, 0 < f v) :
    landauWeakPairing γ f (fun v => Real.log (f v)) = -landauEntropyDissipation γ f ∧
      landauWeakPairing γ f (fun v => Real.log (f v)) ≤ 0 := by
  have heq : landauWeakPairing γ f (fun v => Real.log (f v)) = -landauEntropyDissipation γ f := by
    unfold landauWeakPairing landauEntropyDissipation
    have hfun : (fun p : V3 × V3 => landauWeakIntegrand γ f (fun v => Real.log (f v)) p) =
        fun p : V3 × V3 => -(2⁻¹ : ℝ) * landauDissipationDensity γ f p := by
      ext p
      exact landauWeakIntegrand_log_eq_neg_half_density hf (fun v => (hpos v).ne') p
    rw [hfun, integral_const_mul]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact neg_nonpos.2 (landauEntropyDissipation_nonneg γ (fun v => (hpos v).le))

/-! ### Maxwellian equilibrium characterization -/

/-- If `g(v) - g(w)` is parallel to `v - w` for all `v, w ∈ ℝ³`, then `g` is affine. -/
theorem eq_affine_of_collinear_sub {g : V3 → V3}
    (h : ∀ v w : V3, ∃ c : ℝ, g v - g w = c • (v - w)) :
    ∃ (b : V3) (c : ℝ), ∀ v : V3, g v = b + c • v := by
  let e0 : V3 := EuclideanSpace.single 0 1
  let e1 : V3 := EuclideanSpace.single 1 1
  obtain ⟨c0, hc0⟩ := h e0 0
  rw [sub_zero] at hc0
  obtain ⟨c1, hc1⟩ := h e1 0
  rw [sub_zero] at hc1
  obtain ⟨c01, hc01⟩ := h e1 e0
  have hrel01 : (c1 - c01) • e1 + (c01 - c0) • e0 = 0 := by
    have hsub : g e1 - g e0 = (g e1 - g 0) - (g e0 - g 0) := by abel
    rw [hc01, hc1, hc0, smul_sub] at hsub
    rw [sub_smul, sub_smul]
    calc c1 • e1 - c01 • e1 + (c01 • e0 - c0 • e0)
        = (c1 • e1 - c0 • e0) - (c01 • e1 - c01 • e0) := by abel
      _ = 0 := by rw [hsub, sub_self]
  have hc1_eq : c1 = c0 := by
    have h0 := congrArg (fun x : V3 => x 0) hrel01
    have h1 := congrArg (fun x : V3 => x 1) hrel01
    simp only [e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add, PiLp.zero_apply] at h0 h1
    linarith
  refine ⟨g 0, c0, fun v => ?_⟩
  obtain ⟨cv, hcv⟩ := h v 0
  rw [sub_zero] at hcv
  suffices hceq : g v - g 0 = c0 • v by exact eq_add_of_sub_eq' hceq
  by_cases hv12 : v 1 ≠ 0 ∨ v 2 ≠ 0
  · obtain ⟨c', hc'⟩ := h v e0
    have hrel : (cv - c') • v + (c' - c0) • e0 = 0 := by
      have hsub : g v - g e0 = (g v - g 0) - (g e0 - g 0) := by abel
      rw [hc', hcv, hc0, smul_sub] at hsub
      rw [sub_smul, sub_smul]
      have : cv • v - c' • v + (c' • e0 - c0 • e0) =
          cv • v - c0 • e0 - (c' • v - c' • e0) := by abel
      rw [this, hsub, sub_self]
    have h0 := congrArg (fun x : V3 => x 0) hrel
    have h1 := congrArg (fun x : V3 => x 1) hrel
    have h2 := congrArg (fun x : V3 => x 2) hrel
    simp only [e0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, mul_one, mul_zero, add_zero, PiLp.zero_apply] at h0 h1 h2
    have hcv_eq : cv = c' := by
      rcases hv12 with hv1 | hv2
      · exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hv1)
      · exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hv2)
    have hc'_eq : c' = c0 := by
      rw [hcv_eq, sub_self, zero_mul, zero_add] at h0
      linarith
    rw [hcv, hcv_eq, hc'_eq]
  · push Not at hv12
    by_cases hv0 : v 0 = 0
    · have hvz : v = 0 := by
        ext i
        fin_cases i
        · exact hv0
        · exact hv12.1
        · exact hv12.2
      simp [hvz]
    · obtain ⟨c', hc'⟩ := h v e1
      have hrel : (cv - c') • v + (c' - c1) • e1 = 0 := by
        have hsub : g v - g e1 = (g v - g 0) - (g e1 - g 0) := by abel
        rw [hc', hcv, hc1, smul_sub] at hsub
        rw [sub_smul, sub_smul]
        have : cv • v - c' • v + (c' • e1 - c1 • e1) =
            cv • v - c1 • e1 - (c' • v - c' • e1) := by abel
        rw [this, hsub, sub_self]
      have h0 := congrArg (fun x : V3 => x 0) hrel
      have h1 := congrArg (fun x : V3 => x 1) hrel
      simp only [e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, mul_one, mul_zero, add_zero, PiLp.zero_apply, hv12.1] at h0 h1
      have hcv_eq : cv = c' := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hv0)
      have hc'_eq : c' = c1 := by linarith
      rw [hcv, hcv_eq, hc'_eq, hc1_eq]

theorem gradient_log_maxwellian (ρ : ℝ) (hρ : 0 < ρ) (u : V3) {T : ℝ} (hT : 0 < T) (v : V3) :
    gradient (fun w : V3 => Real.log (maxwellian ρ u T w)) v = (-T⁻¹) • (v - u) := by
  have heq : (fun w : V3 => Real.log (maxwellian ρ u T w)) =
      fun w : V3 => (Real.log (ρ / (2 * Real.pi * T) ^ (finrank ℝ V3 / 2 : ℝ)) -
        ‖u‖ ^ 2 / (2 * T)) + ⟪T⁻¹ • u, w⟫ + (-(2 * T)⁻¹) * ‖w‖ ^ 2 := by
    ext w
    unfold maxwellian
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
      norm_sub_sq_real, real_inner_smul_left, real_inner_comm u w]
    field_simp
    ring
  rw [heq, gradient_collisionInvariant]
  have h1 : 2 * -(2 * T)⁻¹ = -T⁻¹ := by field_simp
  rw [h1]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem landauDissipationDensity_maxwellian (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u : V3)
    {T : ℝ} (hT : 0 < T) (p : V3 × V3) :
    landauDissipationDensity γ (maxwellian ρ u T) p = 0 := by
  unfold landauDissipationDensity
  rw [gradient_log_maxwellian ρ hρ u hT p.1, gradient_log_maxwellian ρ hρ u hT p.2]
  have hsub : (-T⁻¹) • (p.1 - u) - (-T⁻¹) • (p.2 - u) = (-T⁻¹) • (p.1 - p.2) := by
    rw [← smul_sub]
    congr 1
    abel
  rw [hsub]
  have hq : landauQuadForm γ (p.1 - p.2) ((-T⁻¹) • (p.1 - p.2)) = 0 := by
    by_cases h : p.1 - p.2 = 0
    · simp [h]
    · exact (landauQuadForm_eq_zero_iff h _).2 ⟨-T⁻¹, rfl⟩
  rw [hq, zero_mul]

theorem landauEntropyDissipationENN_maxwellian (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u : V3)
    {T : ℝ} (hT : 0 < T) :
    landauEntropyDissipationENN γ (maxwellian ρ u T) = 0 := by
  simp [landauEntropyDissipationENN, landauDissipationDensity_maxwellian γ hρ u hT]

theorem landauEntropyDissipation_maxwellian (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u : V3)
    {T : ℝ} (hT : 0 < T) :
    landauEntropyDissipation γ (maxwellian ρ u T) = 0 := by
  simp [landauEntropyDissipation, landauDissipationDensity_maxwellian γ hρ u hT]

theorem continuous_gradient_log {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v) :
    Continuous (gradient (fun v : V3 => Real.log (f v))) := by
  have hlog : ContDiff ℝ 1 (fun v : V3 => Real.log (f v)) :=
    hf.log (fun v => (hpos v).ne')
  have hfd : Continuous (fderiv ℝ (fun v : V3 => Real.log (f v))) :=
    hlog.continuous_fderiv one_ne_zero
  exact (InnerProductSpace.toDual ℝ V3).symm.continuous.comp hfd

theorem measurable_landauDissipationDensity_of_pos (γ : ℝ) {f : V3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v) :
    Measurable (landauDissipationDensity γ f) := by
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous (gradient (fun v : V3 => Real.log (f v))) :=
    continuous_gradient_log hf hpos
  unfold landauDissipationDensity landauQuadForm landauMatrix
  fun_prop

theorem volume_diag_eq_zero : (volume : Measure (V3 × V3)) {p : V3 × V3 | p.1 = p.2} = 0 := by
  have hker : {p : V3 × V3 | p.1 = p.2} =
      (LinearMap.ker (LinearMap.fst ℝ V3 V3 - LinearMap.snd ℝ V3 V3) : Set (V3 × V3)) := by
    ext p
    simp [sub_eq_zero]
  rw [hker]
  have : (volume : Measure (V3 × V3)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure V3).prod (volume : Measure V3)).IsAddHaarMeasure
  refine Measure.addHaar_submodule _ _ fun htop => ?_
  have h1 : (LinearMap.fst ℝ V3 V3 - LinearMap.snd ℝ V3 V3) (EuclideanSpace.single 0 1, 0) = 0 :=
    LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
  have h2 := congrArg (fun x : V3 => x 0) h1
  simp at h2

theorem ae_ne_prod : ∀ᵐ p : V3 × V3 ∂volume, p.1 ≠ p.2 := by
  rw [ae_iff]
  simpa using volume_diag_eq_zero

theorem mass_pos_of_cont_pos {f : V3 → ℝ} (hf : Integrable f) (_hc : Continuous f)
    (hpos : ∀ v, 0 < f v) : 0 < mass f := by
  rw [mass, integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun v => (hpos v).le) hf]
  have hsup : Function.support f = univ := by
    ext v
    simp [(hpos v).ne']
  rw [hsup]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

theorem temperature_pos_of_cont_pos {f : V3 → ℝ} (hf : Integrable f)
    (hE : Integrable fun v : V3 => f v * ‖v - meanVelocity f‖ ^ 2)
    (hc : Continuous f) (hpos : ∀ v, 0 < f v) : 0 < temperature f := by
  unfold temperature
  have hm := mass_pos_of_cont_pos hf hc hpos
  refine mul_pos (by rw [finrank_euclideanSpace_fin]; positivity) ?_
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun v => mul_nonneg (hpos v).le (sq_nonneg _)) hE]
  have hsup : Function.support (fun v : V3 => f v * ‖v - meanVelocity f‖ ^ 2) =
      {meanVelocity f}ᶜ := by
    ext v
    simp [(hpos v).ne', sub_eq_zero]
  rw [hsup]
  have hmeas : (volume : Measure V3) {meanVelocity f} = 0 := by simp
  have : (volume : Measure V3) ({meanVelocity f}ᶜ) = (volume : Measure V3) univ := by
    simpa [Set.compl_eq_univ_sdiff] using measure_sdiff_null (s := (univ : Set V3)) hmeas
  rw [this]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

/-- Forward direction of the Landau equilibrium characterization: if the dissipation density
vanishes almost everywhere for an integrable positive `C¹` density, then `f` equals its local
Maxwellian everywhere. -/
theorem eq_localMaxwellian_of_ae_dissipation_eq_zero {γ : ℝ} {f : V3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v) (hint : Integrable f)
    (h0 : landauDissipationDensity γ f =ᵐ[volume] 0) :
    ∃ (u : V3) (T : ℝ), 0 < T ∧ f = maxwellian (mass f) u T := by
  set g : V3 → V3 := gradient (fun v : V3 => Real.log (f v)) with hg
  have hgc : Continuous g := continuous_gradient_log hf hpos
  have hcol_ae : ∀ᵐ p : V3 × V3 ∂volume,
      ‖p.1 - p.2‖ ^ 2 * ‖g p.1 - g p.2‖ ^ 2 - ⟪p.1 - p.2, g p.1 - g p.2⟫ ^ 2 = 0 := by
    filter_upwards [h0, ae_ne_prod] with p hp hne
    change landauQuadForm γ (p.1 - p.2) (g p.1 - g p.2) * (f p.1 * f p.2) = 0 at hp
    rw [mul_eq_zero, or_iff_left (mul_pos (hpos p.1) (hpos p.2)).ne',
      landauQuadForm_eq_norm, mul_eq_zero,
      or_iff_right (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) γ).ne'] at hp
    exact hp
  have hcont_col : Continuous fun p : V3 × V3 =>
      ‖p.1 - p.2‖ ^ 2 * ‖g p.1 - g p.2‖ ^ 2 - ⟪p.1 - p.2, g p.1 - g p.2⟫ ^ 2 := by
    fun_prop
  have hcol_all : ∀ p : V3 × V3,
      ‖p.1 - p.2‖ ^ 2 * ‖g p.1 - g p.2‖ ^ 2 - ⟪p.1 - p.2, g p.1 - g p.2⟫ ^ 2 = 0 :=
    fun p => congrFun (hcont_col.ae_eq_iff_eq volume continuous_const |>.1 hcol_ae) p
  have hcol : ∀ v w : V3, ∃ c : ℝ, g v - g w = c • (v - w) := by
    intro v w
    by_cases hvw : v = w
    · subst hvw; exact ⟨0, by simp⟩
    · exact (norm_sq_mul_sub_inner_sq_eq_zero_iff (sub_ne_zero.2 hvw) _).1 (hcol_all (v, w))
  obtain ⟨b, c, hbc⟩ := eq_affine_of_collinear_sub hcol
  let h : V3 → ℝ := fun v => Real.log (f v) - ⟪b, v⟫ - (c / 2) * ‖v‖ ^ 2
  have hh_diff : Differentiable ℝ h := by
    intro v
    have h1 : DifferentiableAt ℝ (fun w => Real.log (f w)) v :=
      (hf.differentiable one_ne_zero v).log (hpos v).ne'
    have h2 : DifferentiableAt ℝ (fun w => ⟪b, w⟫) v := (innerSL ℝ b).differentiableAt
    have h3 : DifferentiableAt ℝ (fun w => (c / 2) * ‖w‖ ^ 2) v :=
      ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (c / 2)).differentiableAt
    exact (h1.sub h2).sub h3
  have hh_fderiv : ∀ v : V3, fderiv ℝ h v = 0 := by
    intro v
    have hgrad : gradient h v = 0 := by
      have hg1 : HasGradientAt (fun w => Real.log (f w)) (g v) v :=
        ((hf.differentiable one_ne_zero v).log (hpos v).ne').hasGradientAt
      have hg2 : HasGradientAt (fun w => ⟪b, w⟫) b v := by
        rw [hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ b).hasFDerivAt
      have hg3 : HasGradientAt (fun w => (c / 2) * ‖w‖ ^ 2) (c • v) v := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (c / 2) using 1
        ext x
        simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]
        ring
      have hsub : HasGradientAt h (g v - b - c • v) v := by
        rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2 hg3 ⊢
        refine ((hg1.sub hg2).sub hg3).congr_fderiv ?_
        ext x
        simp
      rw [hsub.gradient, hbc v]
      abel
    have hdual := congrArg (InnerProductSpace.toDual ℝ V3) hgrad
    simpa [gradient] using hdual
  have hh_const : ∀ v : V3, h v = h 0 := fun v =>
    is_const_of_fderiv_eq_zero hh_diff hh_fderiv v 0
  set a : ℝ := h 0 with ha
  have hf_exp : ∀ v : V3, f v = Real.exp (a + ⟪b, v⟫ + (c / 2) * ‖v‖ ^ 2) := by
    intro v
    have hv := hh_const v
    have hlog : Real.log (f v) = a + ⟪b, v⟫ + (c / 2) * ‖v‖ ^ 2 := by
      change Real.log (f v) - ⟪b, v⟫ - (c / 2) * ‖v‖ ^ 2 = a at hv
      linarith
    rw [← hlog, Real.exp_log (hpos v)]
  have hc2_neg : c / 2 < 0 :=
    neg_of_integrable_exp (hint.congr (ae_of_all _ hf_exp))
  have hc_neg : c < 0 := by linarith
  set T : ℝ := (-c)⁻¹ with hT
  have hTpos : 0 < T := inv_pos.2 (neg_pos.2 hc_neg)
  set u : V3 := T • b with hu
  set ρ : ℝ := Real.exp (a - ‖b‖ ^ 2 / (2 * c)) * (2 * Real.pi * T) ^ (finrank ℝ V3 / 2 : ℝ)
  have hfM : f = maxwellian ρ u T := by
    ext v
    rw [hf_exp v]
    unfold maxwellian
    have hnorm_pos : (0 : ℝ) < (2 * Real.pi * T) ^ (finrank ℝ V3 / 2 : ℝ) := by positivity
    rw [show ρ / (2 * Real.pi * T) ^ (finrank ℝ V3 / 2 : ℝ) =
        Real.exp (a - ‖b‖ ^ 2 / (2 * c)) by
          have hne : (2 * Real.pi * T) ^ (finrank ℝ V3 / 2 : ℝ) ≠ 0 := hnorm_pos.ne'
          exact (div_eq_iff hne).2 (by
            simp only [ρ]),
      ← Real.exp_add]
    congr 1
    rw [hu, hT, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      real_inner_comm v b, mul_pow, sq_abs]
    have hc0 : c ≠ 0 := hc_neg.ne
    field_simp
    ring
  have hmass : mass f = ρ := by
    rw [hfM, mass_maxwellian ρ u hTpos]
  exact ⟨u, T, hTpos, by rwa [hmass]⟩

theorem eq_localMaxwellian_of_eq_maxwellian {f : V3 → ℝ} {ρ : ℝ} {u : V3} {T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (hf : f = maxwellian ρ u T) :
    f = localMaxwellian f := by
  subst hf
  unfold localMaxwellian
  rw [mass_maxwellian ρ u hT, meanVelocity_maxwellian hρ u hT, temperature_maxwellian hρ u hT]

/-- **Maxwellian equilibrium characterization (in `ℝ≥0∞`).** For any potential exponent `γ : ℝ`
and any integrable strictly positive `C¹` density `f : V3 → ℝ`, `D_L^γ(f) = 0` if and only if
`f = localMaxwellian f`. -/
theorem landauEntropyDissipationENN_eq_zero_iff (γ : ℝ) {f : V3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v) (hint : Integrable f) :
    landauEntropyDissipationENN γ f = 0 ↔ f = localMaxwellian f := by
  have hm := mass_pos_of_cont_pos hint hf.continuous hpos
  constructor
  · intro h
    unfold landauEntropyDissipationENN at h
    rw [mul_eq_zero, or_iff_right (by simp),
      lintegral_eq_zero_iff (measurable_landauDissipationDensity_of_pos γ hf hpos).ennreal_ofReal] at h
    have hae : landauDissipationDensity γ f =ᵐ[volume] 0 := by
      filter_upwards [h] with p hp
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 hp)
        (landauDissipationDensity_nonneg γ (fun v => (hpos v).le) p)
    obtain ⟨u, T, hT, hfM⟩ := eq_localMaxwellian_of_ae_dissipation_eq_zero hf hpos hint hae
    exact eq_localMaxwellian_of_eq_maxwellian hm hT hfM
  · intro h
    have hTpos : 0 < temperature f := by
      set u := meanVelocity f
      set T := temperature f
      by_contra hTn
      push Not at hTn
      rcases eq_or_lt_of_le hTn with hT0 | hTneg
      · have h0 := congrFun h 0
        unfold localMaxwellian maxwellian at h0
        change f 0 = mass f / (2 * Real.pi * T) ^ (finrank ℝ V3 / 2 : ℝ) *
          Real.exp (-‖(0 : V3) - u‖ ^ 2 / (2 * T)) at h0
        rw [hT0] at h0
        simp at h0
        exact (hpos 0).ne' h0
      · have hfu : f u = mass f / (2 * Real.pi * T) ^ (finrank ℝ V3 / 2 : ℝ) := by
          have := congrFun h u
          unfold localMaxwellian maxwellian at this
          simpa [u, T] using this
        have hle : ∀ v : V3, f u ≤ f v := by
          intro v
          have hv := congrFun h v
          unfold localMaxwellian maxwellian at hv
          change f v = mass f / (2 * Real.pi * T) ^ (finrank ℝ V3 / 2 : ℝ) *
            Real.exp (-‖v - u‖ ^ 2 / (2 * T)) at hv
          rw [hv, ← hfu]
          have hexp : 1 ≤ Real.exp (-‖v - u‖ ^ 2 / (2 * T)) := by
            rw [Real.one_le_exp_iff]
            exact div_nonneg_of_nonpos (by nlinarith [sq_nonneg ‖v - u‖]) (by linarith)
          exact le_mul_of_one_le_right (hpos u).le hexp
        have hconst : Integrable fun _ : V3 => f u :=
          hint.mono' aestronglyMeasurable_const (ae_of_all _ fun v => by
            rw [Real.norm_of_nonneg (hpos u).le]
            exact hle v)
        rcases integrable_const_iff.1 hconst with h0 | hfin
        · exact (hpos u).ne' h0
        · exact hfin.measure_univ_lt_top.ne
            (measure_univ_of_isAddLeftInvariant (volume : Measure V3))
    rw [h]
    exact landauEntropyDissipationENN_maxwellian γ hm _ hTpos

/-- **Maxwellian equilibrium characterization (real-valued).** For any potential exponent `γ : ℝ`
and any integrable strictly positive `C¹` density `f : V3 → ℝ` with integrable dissipation density,
`D_L^γ(f) = 0` if and only if `f = localMaxwellian f`. -/
theorem landauEntropyDissipation_eq_zero_iff (γ : ℝ) {f : V3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v) (hint : Integrable f)
    (hdiss : Integrable (landauDissipationDensity γ f)) :
    landauEntropyDissipation γ f = 0 ↔ f = localMaxwellian f := by
  rw [landauEntropyDissipation_eq_toReal (fun v => (hpos v).le) hdiss,
    ENNReal.toReal_eq_zero_iff, or_iff_left (landauEntropyDissipationENN_ne_top hdiss)]
  exact landauEntropyDissipationENN_eq_zero_iff γ hf hpos hint

/-- **Equilibria of the 3D Landau–Coulomb operator.** For any `γ : ℝ` and any integrable strictly
positive `C¹` density `f : V3 → ℝ` with integrable dissipation density, the following are
equivalent. -/
theorem landau_equilibrium_tfae (γ : ℝ) {f : V3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v) (hint : Integrable f)
    (hdiss : Integrable (landauDissipationDensity γ f)) :
    List.TFAE [
      landauWeakPairing γ f (fun v => Real.log (f v)) = 0,
      landauEntropyDissipation γ f = 0,
      landauEntropyDissipationENN γ f = 0,
      f = localMaxwellian f,
      ∃ (ρ : ℝ) (u : V3) (T : ℝ), 0 < ρ ∧ 0 < T ∧ f = maxwellian ρ u T] := by
  have hm := mass_pos_of_cont_pos hint hf.continuous hpos
  tfae_have 1 ↔ 2 := by
    rw [(landau_h_theorem γ (hf.differentiable one_ne_zero) hpos).1, neg_eq_zero]
  tfae_have 2 ↔ 3 := by
    rw [landauEntropyDissipation_eq_toReal (fun v => (hpos v).le) hdiss,
      ENNReal.toReal_eq_zero_iff, or_iff_left (landauEntropyDissipationENN_ne_top hdiss)]
  tfae_have 3 ↔ 4 := landauEntropyDissipationENN_eq_zero_iff γ hf hpos hint
  tfae_have 3 → 5 := by
    intro h
    unfold landauEntropyDissipationENN at h
    rw [mul_eq_zero, or_iff_right (by simp),
      lintegral_eq_zero_iff (measurable_landauDissipationDensity_of_pos γ hf hpos).ennreal_ofReal] at h
    have hae : landauDissipationDensity γ f =ᵐ[volume] 0 := by
      filter_upwards [h] with p hp
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 hp)
        (landauDissipationDensity_nonneg γ (fun v => (hpos v).le) p)
    obtain ⟨u, T, hT, hfM⟩ := eq_localMaxwellian_of_ae_dissipation_eq_zero hf hpos hint hae
    exact ⟨mass f, u, T, hm, hT, hfM⟩
  tfae_have 5 → 4 := by
    rintro ⟨ρ, u, T, hρ, hT, hfM⟩
    exact eq_localMaxwellian_of_eq_maxwellian hρ hT hfM
  tfae_finish

end TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb
