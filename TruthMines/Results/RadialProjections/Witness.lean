module

public import TruthMines.Results.RadialProjections.Truncation
public import TruthMines.Results.RadialProjections.Flat

/-!
# The gap accumulated along the rays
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
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

open TruthMines.CramerWold.Sharp

variable {n m k p N : ℕ} {f : Space (n+2) → ℝ} {a r h s t H : ℝ}
variable [NeZero m]

lemma Spacing.right_flat (hs : Spacing (steps (n+2) p) m h)
    (hf : Detects (sweep (front n m (steps (n+2) p) h)) r f p H)
    (hr : 2*r < collar (n+2) h) (ht : 0 < t) (hs' : 1 < s)
    {c : ℝ} (hc : Smooth (c • ladder f p t N) p 1) :
    Flat (sample n m p h s t false) (c • ladder f p t N) p := by
  have := sample_prob (m := m) n p h t hs' false
  apply flat_of hc
  intro u hu hb hz
  have hi : Integrable u (sample n m p h s t false) :=
    Integrable.of_bound hu.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hb y).1]; exact (hb y).2)
  rw [sample,radiate_integral hs' hu hi]
  apply integral_eq_zero_of_ae
  filter_upwards [support hs'] with a ha
  apply hs.target p (by fun_prop)
  intro y hy
  apply hz
  filter_upwards [ladder_miss hf hr hy ht (zero_le_one.trans ha) N] with x hx
  rw [Pi.smul_apply,hx,smul_zero]

lemma Spacing.read_sample (hs : Spacing (steps (n+2) p) m h)
    (hf : Detects (sweep (front n m (steps (n+2) p) h)) r f p H)
    (hr : 2*r < collar (n+2) h) (ht : 0 < t) (hp : 0 < p) (hps : (p:ℝ) < s)
    (hc : Continuous (ladder f p t N))
    (hN : (s/(s-p))/2 ≤ ∫ a in Set.Iic (radius N), a^p ∂law s) :
    (1/(2:ℝ)^(steps (n+2) p)/2 * (t/2)^p) * ((s/(s-p))/2) ≤
      gap (sample n m p h s t true) (sample n m p h s t false) (ladder f p t N) := by
  let k := steps (n+2) p
  let C := 1/(2:ℝ)^k/2 * (t/2)^p
  have hs' := one_lt_shape hp hps
  have := probability hs'
  have hl (b : Bool) : Integrable (ladder f p t N) (radiate (pair n m k p h b) s t) := by
    have := radiate_prob (pair n m k p h b) hs' t
    exact ladder_integrable hf ht N _
  have hz : (∫ a, ∫ y, ladder f p t N ((t*a) • y) ∂pair n m k p h false ∂law s) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [support hs'] with a ha
    exact hs.target p (by fun_prop) (fun y hy =>
      (ladder_miss hf hr hy ht (zero_le_one.trans ha) N).eq_of_nhds)
  have hi : Integrable (fun a => ∫ x, ladder f p t N ((t*a) • x) ∂pair n m k p h true)
      (law s) := by
    have hi' : Integrable (fun z : ℝ × Space (n+2) => ladder f p t N ((t*z.1) • z.2))
        ((law s).prod (pair n m k p h true)) := (hl true).comp_aemeasurable (by fun_prop)
    exact hi'.integral_prod_left
  rw [gap,sample,sample,radiate_integral hs' hc (hl true),radiate_integral hs' hc (hl false),
    hz,sub_zero]
  refine (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ C)).trans ?_
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := Set.Iic (radius N)) hi
    (ae_of_all _ (fun _ => integral_nonneg (fun _ => ladder_nn hf ht N _))))
  apply integral_mono_ae ((power_int hp hps).const_mul C).integrableOn hi.integrableOn
  filter_upwards [ae_restrict_of_ae (support hs'),ae_restrict_mem measurableSet_Iic] with a ha hu
  exact hs.read_front hf ht hc ha hu

end TruthMines.RadialProjections
