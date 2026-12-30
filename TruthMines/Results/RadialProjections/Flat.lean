module

public import TruthMines.Results.Zolotarev.Upper
public import TruthMines.Results.Zolotarev.Calibration
public import TruthMines.Results.WeightedFourier.Upper

/-!
# One smooth witness for both testing and transport
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d p : ℕ} {μ ν : Measure (Space d)} {f : Space d → ℝ} {D : ℝ}

def Flat (ν : Measure (Space d)) (f : Space d → ℝ) (p : ℕ) :=
  ∀ᵐ y ∂ν, ∀ i < p, iteratedFDeriv ℝ i f y = 0

lemma Flat.zero (h : Flat ν f p) (hp : 0 < p) : ∀ᵐ y ∂ν, f y = 0 := by
  filter_upwards [h] with y hy
  exact norm_eq_zero.mp (by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),hy 0 hp,norm_zero])

lemma Flat.cost (h : Flat ν f p) (hf : Smooth f p 1) :
    ∀ᵐ y ∂ν, ∀ x, f x ≤ dist x y ^ p := by
  filter_upwards [h] with y hy
  have ha : Anchored (fun z => f (z + y)) p 1 := by
    refine ⟨⟨hf.regular.comp (contDiff_id.add contDiff_const),fun x => ?_⟩,fun i hi => ?_⟩
    · rw [iteratedFDeriv_comp_add_right]
      exact hf.bound _
    rw [iteratedFDeriv_comp_add_right,zero_add,hy i hi]
  intro x
  have ht := ha.value (x-y)
  rw [sub_add_cancel,one_mul,← dist_eq_norm] at ht
  exact (le_abs_self _).trans (ht.trans (div_le_self (by positivity)
    (by exact_mod_cast Nat.factorial_pos p)))

lemma dist_power_int (hμ : Integrable (fun x => ‖x‖^p) μ) (hν : Integrable (fun y => ‖y‖^p) ν)
    {γ : Measure (Space d × Space d)} (hl : γ.fst = μ) (hr : γ.snd = ν) :
    Integrable (fun z => dist z.1 z.2 ^ p) γ := by
  subst μ ν
  have h1 : Integrable (fun z => ‖z.1‖^p) γ := hμ.comp_aemeasurable measurable_fst.aemeasurable
  have h2 : Integrable (fun z => ‖z.2‖^p) γ := hν.comp_aemeasurable measurable_snd.aemeasurable
  refine ((h1.add h2).const_mul ((2:ℝ)^p)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  dsimp only [Pi.add_apply]
  have he := dist_le_norm_add_norm z.1 z.2
  rcases le_total ‖z.1‖ ‖z.2‖ with hv|hv
  · have hb := pow_le_pow_left₀ dist_nonneg (show dist z.1 z.2 ≤ 2*‖z.2‖ by linarith) p
    rw [mul_pow] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
  have hb := pow_le_pow_left₀ dist_nonneg (show dist z.1 z.2 ≤ 2*‖z.1‖ by linarith) p
  rw [mul_pow] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

lemma Flat.plan (h : Flat ν f p) (hf : Smooth f p 1) (hp : 0 < p) (hi : Integrable f μ)
    (hμ : Integrable (fun x => ‖x‖^p) μ) (hν : Integrable (fun y => ‖y‖^p) ν)
    {γ : Measure (Space d × Space d)} (hl : γ.fst = μ) (hr : γ.snd = ν) :
    Integrable (fun z => dist z.1 z.2 ^ p) γ ∧ gap μ ν f ≤ ∫ z, dist z.1 z.2 ^ p ∂γ := by
  have hj := dist_power_int hμ hν hl hr
  rw [gap,integral_eq_zero_of_ae (h.zero hp),sub_zero]
  subst μ ν
  rw [Measure.fst,integral_map measurable_fst.aemeasurable hf.regular.continuous.aestronglyMeasurable]
  refine ⟨hj,integral_mono_ae (hi.comp_aemeasurable measurable_fst.aemeasurable) hj ?_⟩
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (h.cost hf)] with z hz using hz z.1

lemma flat_of [IsFiniteMeasure ν] (hf : Smooth f p D)
    (h : ∀ u : Space d → ℝ, Continuous u → (∀ y, 0 ≤ u y ∧ u y ≤ 1) →
      (∀ y, (f =ᶠ[𝓝 y] fun _ => 0) → u y = 0) → ∫ y, u y ∂ν = 0) :
    Flat ν f p := by
  refine ae_all_iff.mpr (fun i => ?_)
  by_cases hi : i < p
  · let u (y : Space d) := min 1 ‖iteratedFDeriv ℝ i f y‖
    have hc : Continuous u := continuous_const.min
      (hf.regular.continuous_iteratedFDeriv (by simp)).norm
    have hn (y) : 0 ≤ u y ∧ u y ≤ 1 :=
      ⟨le_min zero_le_one (norm_nonneg _),min_le_left ..⟩
    have hi' := Integrable.of_bound (μ := ν) hc.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hn y).1]; exact (hn y).2)
    have hz (y) (he : f =ᶠ[𝓝 y] fun _ => 0) : u y = 0 := by
      unfold u
      rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
      by_cases h0 : i = 0
      · rw [h0,norm_iteratedFDeriv_zero]
        simp
      rw [iteratedFDeriv_const_of_ne h0]
      simp
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun y => (hn y).1) hi').mp (h u hc hn hz)]
      with y hy
    intro _
    by_contra he
    have : 0 < u y := lt_min zero_lt_one (norm_pos_iff.mpr he)
    exact this.ne' hy
  exact ae_of_all _ fun _ h' => (hi h').elim

end TruthMines.RadialProjections
