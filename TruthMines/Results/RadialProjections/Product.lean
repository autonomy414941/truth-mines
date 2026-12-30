module

public import TruthMines.Results.RadialProjections.Carriers

/-!
# Independent Pareto dilation of a template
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

open TruthMines.CramerWold.Sharp

variable {d n m k p : ℕ} {s t L q A : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def radiate (μ : Measure (Space d)) (s t : ℝ) :=
  ((law s).prod μ).map (fun z => (t*z.1) • z.2)

lemma radiate_prob (μ : Measure (Space d)) [IsProbabilityMeasure μ] (hs : 1 < s) (t : ℝ) :
    IsProbabilityMeasure (radiate μ s t) := by
  have := probability hs
  constructor
  rw [radiate,Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]

lemma radiate_integral {f : Space d → ℝ} (hs : 1 < s) (hf : Continuous f)
    (hi : Integrable f (radiate μ s t)) :
    (∫ x, f x ∂radiate μ s t) = ∫ r, ∫ x, f ((t*r) • x) ∂μ ∂law s := by
  have := probability hs
  rw [radiate,integral_map (by fun_prop) hf.aestronglyMeasurable]
  exact integral_prod _ (hi.comp_aemeasurable (by fun_prop))

lemma radiate_dual {f : Space d → ℝ} (hs : 1 < s) (hf : Continuous f)
    (hi : Integrable f (radiate μ s t)) :
    (∫ x, f x ∂radiate μ s t) = ∫ x, ∫ r, f ((t*r) • x) ∂law s ∂μ := by
  have := probability hs
  rw [radiate,integral_map (by fun_prop) hf.aestronglyMeasurable]
  exact integral_prod_symm _ (hi.comp_aemeasurable (by fun_prop))

lemma radiate_bound (hμ : Inside μ A) (hs : 1 < s) (ht : 0 < t) (hA : 0 < A) {r : ℝ}
    (hr : 0 ≤ r) (hu : r < s) :
    Integrable (fun x => ‖x‖^r) (radiate μ s t) ∧
    (∫ x, ‖x‖^r ∂radiate μ s t) ≤ (t*A)^r * (s/(s-r)) := by
  have := probability hs
  have hi := ((pareto_int hs hu).const_mul ((t*A)^r)).comp_fst μ
  have he : ∀ᵐ z ∂(law s).prod μ, ‖(t*z.1) • z.2‖^r ≤ (t*A)^r * z.1^r := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (support hs),
      Measure.quasiMeasurePreserving_snd.ae hμ] with z hz hx
    have hz' : 0 ≤ z.1 := zero_le_one.trans hz
    rw [← Real.mul_rpow (by positivity) hz',norm_smul,Real.norm_of_nonneg (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hr
    rw [mul_right_comm t A]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hj : Integrable (fun z : ℝ × Space d => ‖(t*z.1) • z.2‖^r) ((law s).prod μ) :=
    hi.mono' (by fun_prop) (by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
      using he)
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).mpr hj,?_⟩
  rw [radiate,integral_map (by fun_prop) (by fun_prop)]
  refine (integral_mono_ae hj hi he).trans_eq ?_
  rw [integral_prod _ hi]
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul,pareto_power hs hu]

lemma radiate_moment (hμ : Inside μ A) (hs : 1 < s) (ht : 0 < t) (hA : 0 < A)
    (hq : 0 ≤ q) (hqs : q < s) (hc : (t*A)^q * (s/(s-q)) ≤ 1) :
    Moment (radiate μ s t) q := by
  obtain ⟨hi,hb⟩ := radiate_bound hμ hs ht hA hq hqs
  exact ⟨hi,hb.trans hc⟩

variable {g : ℝ → ℝ} {θ : Space d}

lemma Growth.projected_int (hg : Growth g p L) (hμ : Inside μ A) (hs : 1 < s) (ht : 0 < t)
    (hA : 0 < A) (hp : (p:ℝ) < s) (hθ : ‖θ‖ = 1) :
    Integrable (fun z => g ⟪z,θ⟫) (radiate μ s t) := by
  have hc := hg.cont
  have hL := hg.nn
  have hi := (radiate_bound hμ hs ht hA (Nat.cast_nonneg p) hp).1
  simp only [Real.rpow_natCast] at hi
  refine Integrable.mono' (hi.const_mul L) (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (hg.bound _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_real_inner_le_norm z θ).trans_eq (by rw [hθ,mul_one])) _) hL)

lemma Growth.dilate (hg : Growth g p L) (ht : 0 < t) :
    Growth (fun z => g (t*z)) p (L * t^p) := by
  have hc := hg.cont
  have hL := hg.nn
  refine ⟨by fun_prop,by positivity,fun x => (hg.bound _).trans_eq ?_⟩
  rw [abs_mul,abs_of_pos ht,mul_pow,mul_assoc]

lemma Growth.line (hg : Growth g p L) (hμ : Inside μ A) (hs : 1 < s) (ht : 0 < t)
    (hA : 0 < A) (hp : (p:ℝ) < s) (hθ : ‖θ‖ = 1) :
    (∫ z, g ⟪z,θ⟫ ∂radiate μ s t) = ∫ x, transform s (fun z => g (t*z)) ⟪x,θ⟫ ∂μ := by
  have hc := hg.cont
  rw [radiate_dual hs (by fun_prop) (hg.projected_int hμ hs ht hA hp hθ)]
  simp only [real_inner_smul_left,transform,← mul_assoc,mul_right_comm t _ (⟪_,θ⟫)]

end TruthMines.RadialProjections
