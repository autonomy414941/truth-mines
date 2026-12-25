module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TruthMines.Core.Analysis.FluidKinetic.WeightedDuality

/-!
# The resolvent of a directional derivative

If `a · ∇ u = w` on a finite-dimensional real inner product space, then `u = (δ + a · ∇)⁻¹ (δ u + w)`
for every `δ > 0`. On the Fourier side the resolvent is multiplication by `(δ + 2πi ξ · a)⁻¹`.

* `resolventSymbol`: this symbol, with `norm_resolventSymbol_sq` for its size and
  `hasTemperateGrowth_resolventSymbol`, which makes it a multiplier of Schwartz functions;
* `integral_mul_fourier_eq_resolvent`: the identity, tested against Fourier transforms of Schwartz
  functions;
* `enorm_integral_mul_fourier_le`: the resulting estimate by Cauchy–Schwarz and Plancherel.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace SchwartzMap FourierTransform LineDeriv ENNReal

namespace TruthMines.Core.Analysis.FluidKinetic

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The Fourier symbol of `(δ + a · ∇)⁻¹`. -/
def resolventSymbol (δ : ℝ) (a ξ : X) : ℂ := (δ + 2 * Real.pi * Complex.I * (⟪ξ, a⟫ : ℝ))⁻¹

lemma resolvent_ne_zero {δ : ℝ} (hδ : 0 < δ) (a ξ : X) :
    (δ + 2 * Real.pi * Complex.I * (⟪ξ, a⟫ : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hδ.ne' this

/-- `|δ + 2πi ξ · a|⁻² = (δ² + (2π ξ · a)²)⁻¹`. -/
lemma norm_resolventSymbol_sq (δ : ℝ) (a ξ : X) :
    ‖resolventSymbol δ a ξ‖ ^ 2 = (δ ^ 2 + (2 * Real.pi * ⟪ξ, a⟫) ^ 2)⁻¹ := by
  have : (δ + 2 * Real.pi * Complex.I * (⟪ξ, a⟫ : ℝ) : ℂ) =
      (δ : ℂ) + ((2 * Real.pi * ⟪ξ, a⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [resolventSymbol, norm_inv, inv_pow, this, Complex.sq_norm, Complex.normSq_add_mul_I]

lemma hasTemperateGrowth_resolventSymbol {δ : ℝ} (hδ : 0 < δ) (a : X) :
    (resolventSymbol δ a).HasTemperateGrowth := by
  have h1 : Function.HasTemperateGrowth fun ξ : X =>
      (1 + ‖2 * Real.pi / δ * ⟪ξ, a⟫‖ ^ 2) ^ (-1 : ℝ) :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1)).comp (by fun_prop)
  have h2 : Function.HasTemperateGrowth fun ξ : X =>
      ((((1 + ‖2 * Real.pi / δ * ⟪ξ, a⟫‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) *
        (((δ ^ 2)⁻¹ : ℝ) * ((δ : ℂ) - 2 * Real.pi * Complex.I * (⟪ξ, a⟫ : ℝ)))) := by
    fun_prop
  convert h2 using 2 with ξ
  refine inv_eq_of_mul_eq_one_right ?_
  set t : ℝ := ⟪ξ, a⟫
  have hd : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hz : ((δ : ℂ) + 2 * Real.pi * Complex.I * t) * ((δ : ℂ) - 2 * Real.pi * Complex.I * t) =
      ((δ ^ 2 * (1 + (2 * Real.pi / δ * t) ^ 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hne : (((1 + (2 * Real.pi / δ * t) ^ 2 : ℝ)) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 + (2 * Real.pi / δ * t) ^ 2 := by positivity
    exact_mod_cast this.ne'
  rw [Real.rpow_neg_one, Real.norm_eq_abs, sq_abs]
  calc _ = (((1 + (2 * Real.pi / δ * t) ^ 2)⁻¹ : ℝ) : ℂ) * ((δ ^ 2)⁻¹ : ℝ) *
        (((δ : ℂ) + 2 * Real.pi * Complex.I * t) * ((δ : ℂ) - 2 * Real.pi * Complex.I * t)) := by
        ring
    _ = 1 := by
        rw [hz]
        have h0 : (1 + (2 * Real.pi / δ * t) ^ 2) ≠ 0 := by positivity
        have h3 : δ ≠ 0 := hδ.ne'
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
        congr 1
        rw [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 h3), inv_mul_cancel₀ h0]

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- **Resolvent identity.** If `a · ∇ u = w` then `u = (δ + a · ∇)⁻¹ (δ u + w)`, here tested against
the Fourier transform of a Schwartz function. -/
theorem integral_mul_fourier_eq_resolvent {u w : X → ℂ} (hu : MemLp u 2) (hw : MemLp w 2) {a : X}
    (h : ∀ φ : 𝓢(X, ℂ), ∫ x, u x * fderiv ℝ φ x a = -∫ x, w x * φ x) {δ : ℝ} (hδ : 0 < δ)
    (φ : 𝓢(X, ℂ)) :
    ∫ x, u x * (𝓕 φ : 𝓢(X, ℂ)) x = ∫ x, (δ * u x + w x) *
      (𝓕 (SchwartzMap.smulLeftCLM ℂ (resolventSymbol δ a) φ) : 𝓢(X, ℂ)) x := by
  set φ' : 𝓢(X, ℂ) := SchwartzMap.smulLeftCLM ℂ (resolventSymbol δ a) φ with hφ'
  set F : 𝓢(X, ℂ) := 𝓕 φ' with hF
  have hg : (inner ℝ · a : X → ℝ).HasTemperateGrowth := by fun_prop
  have e0 : (𝓕 φ : 𝓢(X, ℂ)) = (δ : ℂ) • F - ∂_{a} F := by
    have hφ : φ = (δ : ℂ) • φ' - -(2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ
        (inner ℝ · a) φ' := by
      ext ξ
      have hne := resolvent_ne_zero hδ a ξ
      have e : φ' ξ = resolventSymbol δ a ξ * φ ξ := by
        rw [hφ', SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_resolventSymbol hδ a),
          smul_eq_mul]
      rw [sub_apply, smul_apply, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply hg, e, resolventSymbol, smul_eq_mul, smul_eq_mul,
        Complex.real_smul]
      calc φ ξ = ((δ + 2 * Real.pi * Complex.I * (⟪ξ, a⟫ : ℝ) : ℂ) *
            (δ + 2 * Real.pi * Complex.I * (⟪ξ, a⟫ : ℝ))⁻¹) * φ ξ := by
              rw [mul_inv_cancel₀ hne, one_mul]
        _ = _ := by ring
    rw [hF, SchwartzMap.lineDerivOp_fourier_eq]
    conv_lhs => rw [hφ]
    simp only [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub, map_smul]
  have e1 : ∀ x, (𝓕 φ : 𝓢(X, ℂ)) x = δ * F x - fderiv ℝ F x a := by
    intro x
    rw [e0, sub_apply, smul_apply, smul_eq_mul]
    rfl
  have i1 : Integrable fun x => u x * F x := hu.integrable_mul (F.memLp 2 volume)
  have i2 : Integrable fun x => u x * fderiv ℝ F x a :=
    hu.integrable_mul ((∂_{a} F).memLp 2 volume)
  have i3 : Integrable fun x => w x * F x := hw.integrable_mul (F.memLp 2 volume)
  calc ∫ x, u x * (𝓕 φ : 𝓢(X, ℂ)) x
      = ∫ x, (δ * (u x * F x) - u x * fderiv ℝ F x a) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [e1 x]
        ring
    _ = (∫ x, δ * (u x * F x)) + ∫ x, w x * F x := by
        rw [integral_sub (i1.const_mul _) i2, h F, sub_neg_eq_add]
    _ = _ := by
        rw [← integral_add (i1.const_mul _) i3]
        refine integral_congr_ae (.of_forall fun x => ?_)
        ring

/-- The resolvent identity as an estimate, by Cauchy–Schwarz and Plancherel. -/
theorem enorm_integral_mul_fourier_le {u w : X → ℂ} (hu : MemLp u 2) (hw : MemLp w 2) {a : X}
    (h : ∀ φ : 𝓢(X, ℂ), ∫ x, u x * fderiv ℝ φ x a = -∫ x, w x * φ x) {δ : ℝ} (hδ : 0 < δ)
    (φ : 𝓢(X, ℂ)) :
    ‖∫ x, u x * (𝓕 φ : 𝓢(X, ℂ)) x‖ₑ ≤ eLpNorm (fun x => δ * u x + w x) 2 volume *
      eLpNorm (fun ξ => resolventSymbol δ a ξ * φ ξ) 2 volume := by
  set φ' : 𝓢(X, ℂ) := SchwartzMap.smulLeftCLM ℂ (resolventSymbol δ a) φ with hφ'
  set F : 𝓢(X, ℂ) := 𝓕 φ' with hF
  have hv : MemLp (fun x => δ * u x + w x) 2 := (hu.const_mul (δ : ℂ)).add hw
  have hval : ⇑φ' = fun ξ => resolventSymbol δ a ξ * φ ξ := by
    funext ξ
    rw [hφ', SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_resolventSymbol hδ a),
      smul_eq_mul]
  have hP : eLpNorm F 2 volume = eLpNorm φ' 2 volume := by
    have := SchwartzMap.norm_fourier_toL2_eq φ'
    rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at this
    exact (ENNReal.toReal_eq_toReal_iff' (F.memLp 2 volume).ne (φ'.memLp 2 volume).ne).mp this
  rw [integral_mul_fourier_eq_resolvent hu hw h hδ φ, ← hval, ← hP]
  exact enorm_integral_mul_le hv.aestronglyMeasurable F.continuous.aestronglyMeasurable

end TruthMines.Core.Analysis.FluidKinetic
