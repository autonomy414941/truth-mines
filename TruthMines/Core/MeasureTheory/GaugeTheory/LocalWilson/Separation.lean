module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransferKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Separation by the Wilson kinetic kernel on one link

A continuous response on a single compact link is determined by its translates
against the Wilson weight. This is the one-link consequence of the strictly
positive product kernel. In applications the response is obtained by applying
a continuous functional to a family of lattice insertions.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson

open _root_.MeasureTheory
open scoped Matrix

variable {N : ℕ}

open WilsonTransfer

/-- Kinetic weight for one time-like plaquette in temporal gauge. -/
def kinetic (β : ℝ) (x y : SUN N) : ℂ :=
  Real.exp (-β * (1 - (x * y⁻¹).1.trace.re / N))

/-- The kinetic weight is the product-Haar kernel on a singleton. -/
theorem kinetic_singleton (β : ℝ) (U V : Unit → SUN N) :
    kinetic β (U ()) (V ()) = (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) := by
  simp [kinetic, wilsonKernelEnergy]

theorem kinetic_ne_zero (β : ℝ) (x y : SUN N) : kinetic β x y ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem kinetic_symm (β : ℝ) (x y : SUN N) : kinetic β x y = kinetic β y x := by
  unfold kinetic
  rw [← re_trace_sun_inv (x * y⁻¹), mul_inv_rev, inv_inv]

theorem continuous_kinetic {X : Type*} [TopologicalSpace X] (β : ℝ)
    {x y : X → SUN N} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun a => kinetic β (x a) (y a) := by
  exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub
      ((continuous_sun_trace_re.comp (hx.mul hy.inv)).div_const _))))

/-- The convolution has trivial nullspace even if tested only at the points of
the group. There is no uniform lower bound on its eigenvalues here. -/
theorem kinetic_separates [NeZero N] {β : ℝ} (hβ : 0 < β)
    {f : SUN N → ℂ} (hf : Continuous f)
    (h : ∀ u : SUN N, ∫ g, kinetic β g u * f g ∂sunHaar N = 0) :
    ∀ g, f g = 0 := by
  let F : C(Unit → SUN N, ℂ) := ⟨fun V => f (V ()), hf.comp (continuous_apply ())⟩
  let J := ContinuousMap.toLp 2 (sunProductHaar N Unit) ℂ (E := ℂ)
  have he : MeasurePreserving (Function.eval ()) (sunProductHaar N Unit) (sunHaar N) :=
    measurePreserving_eval (fun _ : Unit => sunHaar N) ()
  have hT : wilsonTransferContinuous β 1 (J F) = 0 := by
    ext U
    rw [wilsonTransferContinuous_eq_integral hβ.le]
    change _ = (0 : ℂ)
    refine Eq.trans ?_ (h (U ()))
    rw [← he.map_eq, integral_map (f := fun g => kinetic β g (U ()) * f g) he.measurable.aemeasurable
      ((continuous_kinetic β continuous_id continuous_const).mul hf).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sunProductHaar N Unit) F]
      with V hV
    change (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) * ((1 : ℂ) * star 1 *
      (J F) V) = kinetic β (V ()) (U ()) * f (V ())
    rw [show (J F) V = f (V ()) from hV, kinetic_symm β (V ()) (U ())]
    rw [kinetic_singleton β U V, star_one, mul_one, one_mul]
  have hz : J F = 0 := by
    by_contra hn
    have hp := wilsonTransferL2_quadratic_pos hβ 1 (fun _ => one_ne_zero) hn
    have ht : wilsonTransferL2 β 1 (J F) = 0 := (congrArg J hT).trans (map_zero J)
    simp [ht] at hp
  have : Measure.IsOpenPosMeasure (sunProductHaar N Unit) := by
    unfold sunProductHaar
    infer_instance
  have hF : F = 0 := ContinuousMap.toLp_injective (𝕜 := ℂ) (p := 2)
    (sunProductHaar N Unit) (hz.trans (map_zero J).symm)
  exact fun g => DFunLike.congr_fun hF (fun _ => g)

/-- Annihilation of kernel averages implies annihilation of every member of
a continuous family. We use this with a physical matrix element for `ℓ`. -/
theorem response_zero [NeZero N] {β : ℝ} (hβ : 0 < β)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (ℓ : C(X, ℂ) →L[ℂ] ℂ) (H : C(SUN N, C(X, ℂ)))
    (h : ∀ u : SUN N, ℓ (∫ g, kinetic β g u • H g ∂sunHaar N) = 0) :
    ∀ g, ℓ (H g) = 0 := by
  apply kinetic_separates hβ (ℓ.continuous.comp H.continuous)
  intro u
  have hi := ((continuous_kinetic β continuous_id (continuous_const (y := u))).smul
    H.continuous).integrable_of_hasCompactSupport (μ := sunHaar N)
      (HasCompactSupport.of_compactSpace _)
  have hu := h u
  rw [← ℓ.integral_comp_comm (φ := fun g => kinetic β g u • H g) hi] at hu
  simpa only [map_smul, smul_eq_mul, Function.comp_apply] using hu

end TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson
