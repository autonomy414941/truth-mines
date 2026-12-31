module

public import TruthMines.Results.RadialProjections.Annulus

/-!
# Uniform derivative cost of each dilated detector
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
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

variable {n d k p N : ℕ} {S : Set (Space (n+2))} {f : Space (n+2) → ℝ} {a r h t H : ℝ}

def replica (f : Space (n+2) → ℝ) (p : ℕ) (v : ℝ) :=
  v^p • (fun x => f (v⁻¹ • x))

lemma replica_smooth (hf : Smooth f p H) (ht : 0 < t) :
    Smooth (replica f p t) p H := by
  have he := scale_smooth hf ht
  refine ⟨he.regular.const_smul (t^p),fun x => ?_⟩
  rw [replica,iteratedFDeriv_const_smul_apply (he.regular.of_le (by simp)).contDiffAt,
    norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (he.bound x) (by positivity : 0 ≤ t^p)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

lemma replica_zero (hS : ∀ x ∈ S, level x ∈ Set.Icc (1/2:ℝ) 2)
    (hf : Detects (sweep S) r f p H) (hr : 2*r ≤ 1/4) (ht : 0 < t) {x : Space (n+2)}
    (hx : level x ∉ Set.Icc (t/4) (5*t)) : replica f p t x = 0 := by
  simp only [replica,Pi.smul_apply,smul_eq_mul]
  apply mul_eq_zero_of_right
  by_contra hn
  obtain ⟨hl,hu⟩ := detector_range hS hf hr hn
  rw [level_scale,← div_eq_inv_mul,le_div_iff₀ ht] at hl
  rw [level_scale,← div_eq_inv_mul,div_le_iff₀ ht] at hu
  exact hx ⟨by linarith,hu⟩

lemma overlap (ht : 0 < t) (v : ℝ) (N : ℕ) :
    ((range (N+1)).filter fun i => v ∈ Set.Icc (t*radius i/4) (5*(t*radius i))).card ≤ 5 := by
  let I := (range (N+1)).filter fun i => v ∈ Set.Icc (t*radius i/4) (5*(t*radius i))
  change I.card ≤ 5
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]
  let i := I.min' h
  have hi : i ∈ I := min'_mem I h
  have he : I ⊆ Finset.Icc i (i+4) := by
    intro j hj
    refine mem_Icc.mpr ⟨min'_le _ _ hj,?_⟩
    by_contra! hn
    have hh := radius_mono (show i + 5 ≤ j by omega)
    rw [show radius (i+5) = 32 * radius i by unfold radius; rw [pow_add]; ring] at hh
    have h1 := (mem_filter.mp hi).2.2
    have h2 := (mem_filter.mp hj).2.1
    nlinarith [mul_pos ht (radius_pos' i)]
  exact (Finset.card_le_card he).trans (by rw [Nat.card_Icc]; omega)

end TruthMines.RadialProjections
