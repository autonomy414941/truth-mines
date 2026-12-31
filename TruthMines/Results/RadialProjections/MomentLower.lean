module

public import TruthMines.Results.RadialProjections.Statement
public import TruthMines.Results.RadialProjections.Examples

/-!
# The simultaneous lower bound down to zero surplus of moments
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (size_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss exponent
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

variable {d n p : ℕ} {q D s A H t : ℝ} {μ ν : Measure (Space d)}

lemma portion_bounds (hp : 0 < p) (hq : (p:ℝ) ≤ q) (hD : 0 < D) :
    0 < portion p q D ∧ portion p q D ≤ 1 ∧ fraction p (shape p q D) * portion p q D ≤ D := by
  have hq' := (Nat.cast_pos.mpr hp).trans_le hq
  have hb : 0 ≤ surplus p q := div_nonneg (sub_nonneg.mpr hq) hq'.le
  have hh := (fraction_bounds hp hq hD).2.2.2
  have he := add_pos_of_nonneg_of_pos hb hD
  unfold portion
  refine ⟨div_pos hD he,(div_le_one he).mpr (le_add_of_nonneg_left hb),?_⟩
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ D/(surplus p q+D))).trans_eq
    (mul_div_cancel₀ _ he.ne')

lemma strong_examples (hp : 0 < p) (hq : (p:ℝ) ≤ q) (hD : 0 < D)
    (hH : 0 < H) (hf : Smooth (bell (n+2)) p H) :
    ∃ μ ν : Measure (Space (n+2)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Moment μ q ∧ Moment ν q ∧ Projected μ ν p D ∧
      Attains μ ν p (reward (n+2) p H / 2 * momentRate (n+2) p q D) := by
  let s := shape p q D
  have hs : q < s := shape_gt hp hq hD
  have hps := hq.trans_lt hs
  have hq' := (Nat.cast_pos.mpr hp).trans_le hq
  obtain ⟨hp',hu,hb⟩ := portion_bounds hp hq hD
  obtain ⟨hh,hj,hk,_⟩ := fraction_bounds hp hq hD
  refine samples hp hps hH hf hh hp' hu hb ?_ ?_
  · have he : fraction p s * (s/(s-p)) = 1/2 := by
      have := sub_pos.mpr hps
      have := hq'.trans hs
      unfold fraction
      field_simp
    rw [he,momentRate]
    exact le_of_eq (by ring)
  intro t ht he μ hμ hm
  have ha : 0 < reach (n+2) p := size_pos ..
  exact radiate_moment hm (one_lt_shape hp hps) ht ha hq'.le hs
    ((mul_le_mul_of_nonneg_right (scale_moment hp ha ht hq hj he)
      (div_pos (hq'.trans hs) (sub_pos.mpr hs)).le).trans hk)

end TruthMines.RadialProjections
