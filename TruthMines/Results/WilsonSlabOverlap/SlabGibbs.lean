module

public import TruthMines.Results.WilsonSlabOverlap.SlabInteraction
public import TruthMines.Results.WilsonSlabOverlap.SlabLaw

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Filter
variable {n : ℕ} [NeZero n]

theorem log_invariance (b : ℝ) (U W V : Field n) (e : Edge n)
    (h : ∀ k, k ≠ e → V k = W k) :
    -wilsonAction b (refresh U V) - localLog b U e V =
    -wilsonAction b (refresh U W) - localLog b U e W := by
  have hs : ∑ p ∈ touching e, (term U V p - term U W p) =
      ∑ p, (term U V p - term U W p) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    apply sub_eq_zero.mpr
    refine congrArg (fun g => (quat g).re) (touch_congr U V W p fun k hk => ?_)
    exact h k (by rintro rfl; exact hp (mem_touching.mpr hk))
  simp only [Finset.sum_sub_distrib] at hs
  unfold wilsonAction localLog
  simp_rw [Nat.cast_ofNat, halfTrace_eq, Finset.sum_sub_distrib]
  unfold term at hs ⊢
  linear_combination -b * hs

theorem log_rotate (b : ℝ) (U : Field n) (e : Edge n) (r : G) (Φ : Field n → ℝ) :
    ∫ W, Real.exp (-localLog b U e W) * Φ (Function.update W e (r * W e)) ∂slabLaw b U =
      ∫ W, Real.exp (-localLog b U e W) * Φ W ∂slabLaw b U := by
  rw [slab_integral, slab_integral]
  let g : Field n := Function.update 1 e r
  have hstep (W : Field n) : g * W = Function.update W e (r * W e) := by
    funext k
    by_cases h : k = e
    · subst k
      simp [g]
    · simp [g, Function.update_of_ne h]
  unfold slabMean
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ:=dg n)
    (fun W => conditionalWeight b U W * (Real.exp (-localLog b U e W) * Φ W)) g)
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  have he := log_invariance b U W (g * W) e
    (fun k hk => by rw [hstep W,Function.update_of_ne hk])
  dsimp only
  rw [← hstep W]
  unfold conditionalWeight boltzmannWeight
  rw [← mul_assoc, ← mul_assoc]
  refine congrArg (· * Φ (g*W)) ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg, ← sub_eq_add_neg, he]

theorem slab_gibbs (b : ℝ) (U : Field n) :
    IsSingleSiteGibbs (sunHaar 2) (localLog b U) (slabLaw b U) := by
  intro e F hF _
  exact integral_siteAverage_of_rotate (H:=localLog b U) (i:=e) (ν:=sunHaar 2)
    (μ:=slabLaw b U) (continuous_log b U e) (fun r Φ _ => log_rotate b U e r Φ) hF

end TruthMines.Results.WilsonSlabOverlap
