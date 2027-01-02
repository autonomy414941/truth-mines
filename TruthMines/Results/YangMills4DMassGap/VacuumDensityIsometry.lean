/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! # Positive vacuum-density multiplication on actual L²

Multiplication by a real positive vacuum amplitude is an isometry
from L² of its squared-density measure into the original L² space.
Pulling back from the exact pushforward of this law then gives the
conditional (vacuum-weighted) decimation isometry, without identifying
the pushforward with a different bare Wilson action.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def squareDensityMeasure (μ : Measure X) (r : X→ℝ) : Measure X :=
  μ.withDensity (fun x=>ENNReal.ofReal (r x^2))

private theorem squareDensity_measurable {r : X→ℝ} (hm : Measurable r) :
    Measurable (fun x=>ENNReal.ofReal (r x^2)) := (hm.pow_const 2).ennreal_ofReal

theorem squareDensity_ac {μ : Measure X} {r : X→ℝ} (hm : Measurable r)
    (hr : ∀ x,0<r x) : μ≪squareDensityMeasure μ r :=
  withDensity_absolutelyContinuous' (squareDensity_measurable hm).aemeasurable
    (Filter.Eventually.of_forall fun x=>(ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hr x))).ne')

theorem vacuumMultiplier_memLp {μ : Measure X} {r : X→ℝ}
    (hm : Measurable r) (hr : ∀ x,0<r x) (f : Lp ℂ 2 (squareDensityMeasure μ r)) :
    MemLp (fun x=>(r x:ℂ)*f x) 2 μ := by
  have hfm : AEStronglyMeasurable (f : X→ℂ) μ :=
    (Lp.aestronglyMeasurable f).mono_ac (squareDensity_ac hm hr)
  have hmC : AEStronglyMeasurable (fun x=>(r x:ℂ)) μ :=
    (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm (hmC.mul hfm)).2
  have hI := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have h' := (integrable_withDensity_iff_integrable_smul' (μ:=μ)
    (squareDensity_measurable hm) (Filter.Eventually.of_forall fun x=>ENNReal.ofReal_lt_top)).1
      (show Integrable (fun x=>‖f x‖^2) (μ.withDensity (fun x=>ENNReal.ofReal (r x^2))) from hI)
  convert h' using 1
  funext x
  simp [Complex.norm_real,Real.norm_of_nonneg (hr x).le,
    ENNReal.toReal_ofReal (sq_nonneg (r x)),smul_eq_mul,mul_pow]

private theorem L2_norm_sq_integral {μ : Measure X} (f : Lp ℂ 2 μ) :
    ‖f‖^2 = ∫ x,‖f x‖^2 ∂μ := by
  apply Complex.ofReal_injective
  rw [show ((‖f‖^2 : ℝ):ℂ)=⟪f,f⟫_ℂ from
    (Complex.ofReal_pow _ _).trans (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) f).symm,MeasureTheory.L2.inner_def,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  exact (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (f x)).trans (Complex.ofReal_pow _ _).symm

/-- Multiplying by a positive real amplitude identifies the weighted
L² norm with the unweighted L² norm. -/
def vacuumMultiplier (μ : Measure X) (r : X→ℝ)
    (hm : Measurable r) (hr : ∀ x,0<r x) :
    Lp ℂ 2 (squareDensityMeasure μ r) →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := (vacuumMultiplier_memLp hm hr f).toLp (fun x=>(r x:ℂ)*f x)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(vacuumMultiplier_memLp hm hr (f+g)).coeFn_toLp,
      (vacuumMultiplier_memLp hm hr f).coeFn_toLp,
      (vacuumMultiplier_memLp hm hr g).coeFn_toLp,
      Lp.coeFn_add ((vacuumMultiplier_memLp hm hr f).toLp _) ((vacuumMultiplier_memLp hm hr g).toLp _),
      (squareDensity_ac (μ:=μ) hm hr).ae_eq (Lp.coeFn_add f g)] with x hfg hf hg ha hb
    rw [hfg,ha,Pi.add_apply,hf,hg,hb,Pi.add_apply,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(vacuumMultiplier_memLp hm hr (c•f)).coeFn_toLp,
      (vacuumMultiplier_memLp hm hr f).coeFn_toLp,
      Lp.coeFn_smul c ((vacuumMultiplier_memLp hm hr f).toLp _),
      (squareDensity_ac (μ:=μ) hm hr).ae_eq (Lp.coeFn_smul c f)] with x hcf hf hs ht
    simp only [RingHom.id_apply]
    rw [hcf,hs,Pi.smul_apply,hf,ht,Pi.smul_apply]
    simp [smul_eq_mul,mul_left_comm]
  norm_map' f := by
    let g := (vacuumMultiplier_memLp hm hr f).toLp (fun x=>(r x:ℂ)*f x)
    change ‖g‖ = ‖f‖
    have H : ‖g‖^2=‖f‖^2 := by
      rw [L2_norm_sq_integral,L2_norm_sq_integral]
      have hE : (∫ x,‖g x‖^2 ∂μ) = ∫ x,‖(r x:ℂ)*f x‖^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [(vacuumMultiplier_memLp hm hr f).coeFn_toLp] with x hx
        rw [show g x=(r x:ℂ)*f x from hx]
      rw [hE]
      change (∫ x,‖(r x:ℂ)*f x‖^2 ∂μ) = ∫ x,‖f x‖^2 ∂(μ.withDensity (fun x=>ENNReal.ofReal (r x^2)))
      rw [integral_withDensity_eq_integral_toReal_smul
        (squareDensity_measurable hm) (Filter.Eventually.of_forall fun x=>ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with x
      simp [Complex.norm_real,Real.norm_of_nonneg (hr x).le,
        ENNReal.toReal_ofReal (sq_nonneg (r x)),smul_eq_mul,mul_pow]
    exact (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg f)).mp H

theorem vacuumMultiplier_apply_ae (μ : Measure X) (r : X→ℝ)
    (hm : Measurable r) (hr : ∀ x,0<r x) (f : Lp ℂ 2 (squareDensityMeasure μ r)) :
    (vacuumMultiplier μ r hm hr f : X→ℂ)=ᵐ[μ] fun x=>(r x:ℂ)*f x :=
  (vacuumMultiplier_memLp hm hr f).coeFn_toLp

/-- The domain law is the genuine pushforward, not a separately
specified coarse equilibrium. -/
def weightedDecimation (μ : Measure X) (r : X→ℝ)
    (hm : Measurable r) (hr : ∀ x,0<r x) (π : X→Y) (hπ : Measurable π) :
    Lp ℂ 2 (Measure.map π (squareDensityMeasure μ r)) →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  (vacuumMultiplier μ r hm hr).comp (Lp.compMeasurePreservingₗᵢ ℂ π ⟨hπ,rfl⟩)

theorem weightedDecimation_apply_ae (μ : Measure X) (r : X→ℝ)
    (hm : Measurable r) (hr : ∀ x,0<r x) (π : X→Y) (hπ : Measurable π)
    (f : Lp ℂ 2 (Measure.map π (squareDensityMeasure μ r))) :
    (weightedDecimation μ r hm hr π hπ f : X→ℂ)=ᵐ[μ] fun x=>(r x:ℂ)*f (π x) := by
  let mp : MeasurePreserving π (squareDensityMeasure μ r) (Measure.map π (squareDensityMeasure μ r)) :=
    ⟨hπ,rfl⟩
  have H := (squareDensity_ac (μ:=μ) hm hr).ae_eq (Lp.coeFn_compMeasurePreserving f mp)
  exact (vacuumMultiplier_apply_ae μ r hm hr (Lp.compMeasurePreservingₗᵢ ℂ π mp f)).trans
    (by
      filter_upwards [H] with x hx
      change (r x:ℂ)*((Lp.compMeasurePreserving π mp) f) x=(r x:ℂ)*f (π x)
      rw [hx]
      rfl)

/-- The Hilbert adjoint is a left inverse of the exact weighted
decimation. This is the actual W*W=I identity. -/
theorem weightedDecimation_adjoint_comp_self (μ : Measure X) (r : X→ℝ)
    (hm : Measurable r) (hr : ∀ x,0<r x) (π : X→Y) (hπ : Measurable π) :
    ContinuousLinearMap.adjoint (weightedDecimation μ r hm hr π hπ).toContinuousLinearMap ∘L
      (weightedDecimation μ r hm hr π hπ).toContinuousLinearMap=1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp
    (weightedDecimation μ r hm hr π hπ).norm_map

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end
