module

public import TruthMines.Results.RadialProjections.Pairing
public import TruthMines.Results.RadialProjections.Flat

/-!
# The spectral bound automatically cancels lower moments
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
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n p : ℕ} {q D s A H t : ℝ} {μ ν : Measure (Space d)} {W : Profile}
    {f χ : Space d → ℝ} {M r L : ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma dilation_prob (μ : Measure (Space d)) [IsProbabilityMeasure μ] (t : ℝ) :
    IsProbabilityMeasure (μ.map (t • ·)) := by
  constructor
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]

lemma dilation_limit (hμ : Budget W p μ) (hc : Cutoff χ p 1) (hn : n ≤ p)
    (T : Tensor n (Space d)) :
    Tendsto (fun t : ℝ => ∫ x, χ (t • x) * diagonal T x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, diagonal T x ∂μ)) := by
  have hh := hc.regular.continuous
  have hd := (diagonal_smooth T).continuous
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖diagonal T x‖)
    (Eventually.of_forall fun _ => by fun_prop)
    (Eventually.of_forall fun t => ae_of_all _ fun x => ?_)
    (hμ.diagonal_integrable hn T).norm (ae_of_all _ fun x => ?_)
  · rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc.unit _)
  have he : Continuous (fun t : ℝ => χ (t • x) * diagonal T x) := by fun_prop
  have hz : χ 0 = 1 := hc.inner 0 (by simp)
  simpa only [zero_smul,hz,one_mul] using
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (he.tendsto 0))

lemma diagonal_map (μ : Measure (Space d)) (hc : Continuous χ)
    (T : Tensor n (Space d)) (t : ℝ) :
    (∫ x, χ x * diagonal T x ∂μ.map (t • ·)) =
      t^n * ∫ x, χ (t • x) * diagonal T x ∂μ := by
  have hd := (diagonal_smooth T).continuous
  rw [integral_map (by fun_prop) (by fun_prop),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [Zolotarev.diagonal]
  rw [T.map_smul_univ (fun _ => t) (fun _ => x)]
  simp [mul_left_comm]

lemma angular_cancel (h : Angular μ ν p D) (hμ : Budget W p μ) (hν : Budget W p ν)
    (hn : n < p) (T : Tensor n (Space d)) : gap μ ν (diagonal T) = 0 := by
  obtain ⟨χ,hc⟩ := cutoff d (by omega : 0 < p) zero_lt_one
  have hd := hc.regular.mul (diagonal_smooth T)
  have hs : HasCompactSupport (fun x => χ x * diagonal T x) :=
    CramerWold.supp (R := 2*1) (fun x hx => by rw [hc.outer _ hx,zero_mul])
  obtain ⟨B,hB,hb⟩ := fixed_test hd hs p
  let G (t : ℝ) := gap μ ν (fun x => χ (t • x) * diagonal T x)
  have he : Tendsto (fun t => |G t|) (𝓝[>] 0) (𝓝 |gap μ ν (diagonal T)|) :=
    ((dilation_limit hμ hc hn.le T).sub (dilation_limit hν hc hn.le T)).abs
  have hv : Tendsto (fun t : ℝ => B * (D * t^(p-n))) (𝓝[>] 0) (𝓝 0) := by
    have hu : Continuous (fun t : ℝ => B * (D * t^(p-n))) := by fun_prop
    simpa [zero_pow (show p-n ≠ 0 by omega)] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hu.tendsto 0))
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto he hv
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have := dilation_prob μ t
  have := dilation_prob ν t
  have hh := hb (h.dilate ht')
  rw [gap,diagonal_map μ hc.regular.continuous,diagonal_map ν hc.regular.continuous,
    ← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < t^n),Real.rpow_natCast] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t^n)
  refine hh.trans_eq ?_
  rw [show t^p = t^n * t^(p-n) by rw [← pow_add,Nat.add_sub_of_le hn.le]]
  ring

end TruthMines.RadialProjections
