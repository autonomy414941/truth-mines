module

public import TruthMines.Results.RadialProjections.Statement
public import TruthMines.Results.RadialProjections.MomentLower

/-!
# Sharp examples with only a weak moment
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
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n p : ℕ} {q D s A H t : ℝ} {μ ν : Measure (Space d)}

open TruthMines.CramerWold.Sharp

lemma radiate_tail [IsProbabilityMeasure μ] (hμ : Inside μ A) (hs : 1 < s) (ht : 0 < t)
    (htA : t*A ≤ 1) (hq : 0 ≤ q) (hqs : q ≤ s) : Tails (radiate μ s t) q 1 := by
  have := probability hs
  have := radiate_prob μ hs t
  intro r hr
  rcases le_total r 1 with h|h
  · exact (mul_le_of_le_one_right (by positivity) measureReal_le_one).trans
      (Real.rpow_le_one hr.le h hq)
  have he : (radiate μ s t).real {x | r ≤ ‖x‖} ≤ (law s).real (Set.Ici r) := by
    rw [measureReal_def,radiate,Measure.map_apply (by fun_prop)
      (measurableSet_le measurable_const (by fun_prop))]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (le_trans (measure_mono_ae
      (t := Set.Ici r ×ˢ (Set.univ : Set (Space d))) ?_) (by simp))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (support hs),
      Measure.quasiMeasurePreserving_snd.ae hμ] with z hz hx
    intro hy
    refine ⟨le_trans hy ?_,Set.mem_univ _⟩
    have hu := zero_lt_one.trans_le hz
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ t*z.1)).trans ?_
    rw [mul_right_comm]
    exact mul_le_of_le_one_left hu.le htA
  rw [tail_eq hs h] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (Real.rpow_le_rpow_of_exponent_le h
    (neg_le_neg hqs))) (by positivity : 0 ≤ r^q)).trans_eq ?_
  rw [Real.rpow_neg hr.le,mul_inv_cancel₀ (by positivity)]

lemma weak_examples (hp : 0 < p) (hq : (p:ℝ) < q) (hD : 0 < D)
    (hH : 0 < H) (hf : Smooth (bell (n+2)) p H) :
    ∃ μ ν : Measure (Space (n+2)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Tails μ q 1 ∧ Tails ν q 1 ∧ Projected μ ν p D ∧
      Attains μ ν p (reward (n+2) p H / 2 * weakRate (n+2) p q D) := by
  have hq' := (Nat.cast_pos.mpr hp).trans hq
  refine samples hp hq hH hf zero_lt_one (lt_min hD zero_lt_one) (min_le_right ..)
    (by simp) ?_ ?_
  · rw [weakRate,one_mul,mul_assoc]
    have := reward_pos (n+2) p hH
    have := sub_pos.mpr hq
    have hz := lt_min hD zero_lt_one
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  intro t ht he μ hμ hm
  have ha : 0 < reach (n+2) p := size_pos ..
  have hw : (t*reach (n+2) p)^p = 1 := by rw [mul_pow,he,div_mul_cancel₀ _ (by positivity)]
  have he' : t*reach (n+2) p ≤ 1 :=
    le_of_not_gt (fun hl => hw.not_gt (one_lt_pow₀ hl hp.ne'))
  exact radiate_tail hm (one_lt_shape hp hq) ht he' hq'.le le_rfl

/-- Witnesses for both moment classes. The same constant works for every
error budget and every admissible moment, down to the endpoint for strong
moments. In each case a single pair forces both lower bounds. -/
theorem lower (hd : 2 ≤ d) (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ {D q : ℝ}, 0 < D →
      ((p:ℝ) ≤ q → ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Moment μ q ∧ Moment ν q ∧ Projected μ ν p D ∧ Attains μ ν p (c * momentRate d p q D)) ∧
      ((p:ℝ) < q → ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Tails μ q 1 ∧ Tails ν q 1 ∧ Projected μ ν p D ∧ Attains μ ν p (c * weakRate d p q D)) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d = n+2 := ⟨d-2,by omega⟩
  obtain ⟨H,hH,hf⟩ := bell_bound (n+2) p
  refine ⟨reward (n+2) p H / 2,div_pos (reward_pos (n+2) p hH) (by norm_num),fun {_ _} hD => ?_⟩
  exact ⟨fun hq => strong_examples hp hq hD hH hf,fun hq => weak_examples hp hq hD hH hf⟩

end TruthMines.RadialProjections
