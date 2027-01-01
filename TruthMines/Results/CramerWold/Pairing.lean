module

public import TruthMines.Results.CramerWold.Angular

/-!
# An averaged Cramér–Wold bound for smoothed tests
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

variable {d : ℕ}

private lemma mem_two {u : Space d → ℝ} (h : ∀ x, 0 ≤ u x)
    (hi : Integrable (fun x => u x ^ 2)) : MemLp u (ENNReal.ofReal 2) := by
  have hc : u = fun x => √(u x ^ 2) := funext fun x => (Real.sqrt_sq (h x)).symm
  have ha : AEStronglyMeasurable u volume := by
    rw [hc]
    exact continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  rw [ENNReal.ofReal_ofNat,memLp_two_iff_integrable_sq_norm ha]
  simpa only [Real.norm_eq_abs,sq_abs] using hi

private lemma cauchy {u v : Space d → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hi : Integrable (fun x => u x ^ 2)) (hj : Integrable (fun x => v x ^ 2)) :
    (∫ x, u x * v x) ^ 2 ≤ (∫ x, u x ^ 2) * (∫ x, v x ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hu) (ae_of_all _ hv) (mem_two hu hi) (mem_two hv hj)
  simp only [← Real.sqrt_eq_rpow,Real.rpow_two] at h
  refine (pow_le_pow_left₀ (integral_nonneg (fun x => mul_nonneg (hu x) (hv x))) h 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

variable {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ℝ} {K : 𝓢(Space d, ℂ)} {g : Orth d}

lemma spectral_pairing {u : Space d → ℂ}
    (hc : Continuous u) (hi : Integrable u) (hu : Integrable (𝓕 u))
    {U V : Space d → ℝ} (hU : ∀ ξ, 0 ≤ U ξ) (hV : ∀ ξ, 0 ≤ V ξ)
    (hiU : Integrable (fun ξ => U ξ ^ 2)) (hiV : Integrable (fun ξ => V ξ ^ 2))
    (h : ∀ ξ, ‖phase μ (turn g ξ) - phase ν (turn g ξ)‖ * ‖𝓕 u ξ‖ = U ξ * V ξ) :
    ‖(∫ x, u (back g x) ∂μ) - (∫ x, u (back g x) ∂ν)‖ ^ 2 ≤
      (∫ ξ, U ξ^2) * (∫ ξ, V ξ^2) := by
  rw [phase_pairing μ g hc hi hu,phase_pairing ν g hc hi hu,
    ← integral_sub (phase_int μ g hu) (phase_int ν g hu)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  simp_rw [← sub_mul,norm_mul,h]
  exact cauchy hU hV hiU hiV

lemma product_bound (f : 𝓢(Space d, ℂ)) {u : Space d → ℂ}
    (hc : Continuous u) (hi : Integrable u) (he : ∀ ξ, 𝓕 u ξ = 𝓕 K ξ * 𝓕 f ξ)
    {U V : Space d → ℝ} (hU : ∀ ξ, 0 ≤ U ξ) (hV : ∀ ξ, 0 ≤ V ξ)
    (hiU : Integrable (fun ξ => U ξ ^ 2)) (hiV : Integrable (fun ξ => V ξ ^ 2))
    (h : ∀ ξ, ‖phase μ (turn g ξ) - phase ν (turn g ξ)‖ * (‖𝓕 K ξ‖ * ‖𝓕 f ξ‖) = U ξ * V ξ) :
    ‖(∫ x, u (back g x) ∂μ) - (∫ x, u (back g x) ∂ν)‖ ^ 2 ≤
      (∫ ξ, U ξ^2) * (∫ ξ, V ξ^2) := by
  have hu : Integrable (𝓕 u) := by
    rw [show 𝓕 u = fun ξ => 𝓕 K ξ * 𝓕 f ξ from funext he]
    exact ((𝓕 K).memLp 2).integrable_mul ((𝓕 f).memLp 2)
  apply spectral_pairing hc hi hu hU hV hiU hiV
  intro ξ
  rw [he,norm_mul,h]

lemma pairing (hs : Spectral μ ν D)
    (hg : (∫ ξ, weight μ ν K g ξ^2) ≤ (∫ x, ‖K x‖^2) * D^2)
    (f : 𝓢(Space d, ℂ)) {u : Space d → ℂ}
    (hc : Continuous u) (hi : Integrable u) (he : ∀ ξ, 𝓕 u ξ = 𝓕 K ξ * 𝓕 f ξ) :
    ‖(∫ x, u (back g x) ∂μ) - (∫ x, u (back g x) ∂ν)‖ ^ 2 ≤
      (∫ ξ, energy f ξ^2) * ((∫ x, ‖K x‖^2) * D^2) := by
  refine (product_bound f hc hi he (fun ξ => mul_nonneg (freq_nonneg ξ) (norm_nonneg _))
    (weight_nonneg μ ν K g) (energy_int f) (hs.square K g) ?_).trans
    (mul_le_mul_of_nonneg_left hg (integral_nonneg (fun _ => sq_nonneg _)))
  intro ξ
  rw [← defect_mul,weight,freq,freq,LinearIsometryEquiv.norm_map]
  ring

end TruthMines.CramerWold
