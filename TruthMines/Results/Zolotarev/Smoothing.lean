module

public import TruthMines.Results.Zolotarev.Radii
public import TruthMines.Results.CramerWold.Patch
public import TruthMines.Results.FourierTransport.Threshold

/-!
# Rotated smoothing and the inverse scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open scoped ContDiff

open scoped Convolution

variable {d p : ℕ} {r R L : ℝ} {f : Space d → ℝ} {g : Orth d}

def average (g : Orth d) (r : ℝ) (f : Space d → ℝ) (x : Space d) :=
  ∫ z : Disk d, f (x - r • turn g z.val) ∂noise d

def rescale (g : Orth d) (r : ℝ) (f : Space d → ℝ) (x : Space d) :=
  f (r • turn g x)

lemma Smooth.rescale (h : Smooth f p L) (g : Orth d) (hr : 0 < r) :
    Smooth (Zolotarev.rescale g r f) p (L * r^p) := by
  let A : Space d →L[ℝ] Space d := r • (turn g).toContinuousLinearMap
  have ha : ‖A‖ ≤ r :=
    A.opNorm_le_bound hr.le (fun x => by
      change ‖r • turn g x‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg hr.le,LinearIsometryEquiv.norm_map])
  refine ⟨h.regular.comp A.contDiff,fun x => ?_⟩
  change ‖iteratedFDeriv ℝ p (f ∘ A) x‖ ≤ _
  rw [A.iteratedFDeriv_comp_right h.regular x (by simp)]
  refine ((iteratedFDeriv ℝ p f (A x)).norm_compContinuousLinearMap_le _).trans ?_
  simp only [prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul (h.bound _) (pow_le_pow_left₀ (norm_nonneg _) ha p) (by positivity) h.nonneg

lemma rescale_support (hs : vanishes f R) (g : Orth d) (hr : 0 < r) :
    vanishes (rescale g r f) (R/r) := by
  intro x hx
  exact hs _ (by rw [norm_smul,Real.norm_of_nonneg hr.le,LinearIsometryEquiv.norm_map]
                 exact (div_lt_iff₀' hr).mp hx)

lemma average_eq (g : Orth d) (hr : 0 < r) (f : Space d → ℝ) (x : Space d) :
    average g r f x = smooth (bell d) (rescale g r f) (back g (r⁻¹ • x)) := by
  rw [average,noise_integral (fun z => f (x - r • turn g z)),smooth,convolution_def]
  simp only [rescale,map_sub,turn_back,smul_sub,smul_inv_smul₀ hr.ne']
  rfl

lemma average_integral (μ : Measure (Space d)) (g : Orth d) (hr : 0 < r) (hc : Continuous f) :
    (∫ x, average g r f x ∂μ) =
      ∫ x, smooth (bell d) (rescale g r f) (back g x) ∂scaled μ r := by
  have he := (smooth_diff (bell d)
    (show Continuous (rescale g r f) by unfold rescale; fun_prop)).continuous
  rw [scaled,integral_map (by fun_prop) (show Continuous (fun x =>
    smooth (bell d) (rescale g r f) (back g x)) by fun_prop).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (average_eq g hr f))

lemma average_int (μ : Measure (Space d)) [IsFiniteMeasure μ] (g : Orth d) (r : ℝ)
    (hf : Continuous f) (hs : vanishes f R) : Integrable (average g r f) μ := by
  have hc : Continuous (average g r f) := average_cont (by unfold Function.uncurry; fun_prop)
  refine hc.integrable_of_hasCompactSupport (supp (R := R + |r|) (fun x hx => ?_))
  unfold average
  refine (integral_congr_ae (g := fun _ => 0) (ae_of_all _ ?_)).trans (integral_zero _ _)
  intro z
  apply hs
  have hb : ‖r • turn g z.val‖ ≤ |r| := by
    rw [norm_smul,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_right (abs_nonneg _) (mem_closedBall_zero_iff.mp z.property)
  linarith [norm_le_norm_sub_add x (r • turn g z.val)]

end TruthMines.Zolotarev
