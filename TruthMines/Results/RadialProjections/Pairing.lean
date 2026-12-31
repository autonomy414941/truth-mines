module

public import TruthMines.Results.Zolotarev.Upper
public import TruthMines.Results.FourierTransport.Estimate

/-!
# Angular error tested against a fixed smooth function
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss exponent
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n p : ℕ} {q D s A H t : ℝ} {μ ν : Measure (Space d)} {W : Profile} {f : Space d → ℝ} {M r L : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open TruthMines.CramerWold (phase pack pack_eq spectral_pairing)

lemma inverse_decay (u : 𝓢(Space d,ℂ)) (p : ℕ) :
    Integrable (fun ξ => (‖u ξ‖ / √(decay p ξ))^2) := by
  obtain ⟨B,hB,hb⟩ := decay_bound u (p + (d+1:ℝ)/2)
  refine ((decay_int (d := d) (le_refl 0)).const_mul B).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),div_pow,Real.sq_sqrt (decay_nn ..),
    div_le_iff₀ (by unfold decay; positivity)]
  refine (hb ξ).trans_eq ?_
  unfold decay
  rw [mul_assoc,← Real.rpow_add (by positivity)]
  congr 2
  ring

lemma fixed_test (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {D : ℝ}, Angular μ ν p D → |gap μ ν f| ≤ B * D := by
  let u := pack hs hf
  let U (ξ : Space d) := ‖𝓕 u ξ‖ / √(decay p ξ)
  let Q := ∫ ξ, U ξ ^ 2
  have hQ : 0 ≤ Q := integral_nonneg (fun _ => sq_nonneg _)
  have hc := volumeFactor_nn d p
  refine ⟨√(Q * volumeFactor d p),by positivity,?_⟩
  intro μ ν _ _ D h
  let V (ξ : Space d) := √(decay p ξ) * residual μ ν ξ
  have hi : Integrable (𝓕 (u : Space d → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 u).integrable
  have he (ξ) : V ξ ^ 2 = decay p ξ * residual μ ν ξ ^ 2 := by
    unfold V
    rw [mul_pow,Real.sq_sqrt (decay_nn ..)]
  have hj : Integrable (fun ξ => V ξ ^ 2) := by
    simp_rw [he]
    exact density_int μ ν (Nat.cast_nonneg p)
  have eq (ξ : Space d) :
      ‖phase μ (turn (1 : Orth d) ξ) - phase ν (turn 1 ξ)‖ * ‖𝓕 (u : Space d → ℂ) ξ‖ =
      U ξ * V ξ := by
    have hu : 0 < decay p ξ := by unfold decay; positivity
    have h1 : turn (1:Orth d) ξ = ξ := by rw [turn,inv_one]; exact orthApply_one _
    unfold U V
    rw [h1,SchwartzMap.fourier_coe]
    unfold phase TruthMines.Core.Analysis.FourierTransport.residual TruthMines.Core.Analysis.FourierTransport.error
    field_simp
  have hb := spectral_pairing (U := U) (V := V) u.continuous u.integrable hi
    (fun ξ => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    (fun ξ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (inverse_decay (𝓕 u) p) hj eq
  have h1 (x : Space d) : back (1:Orth d) x = x := orthApply_one x
  simp only [u,h1,pack_eq,integral_complex_ofReal,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,he] at hb
  have hd := h.nn
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left (h.radial (Nat.cast_nonneg _)) hQ)

end TruthMines.RadialProjections
