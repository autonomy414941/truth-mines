module

public import TruthMines.Results.CramerWold.Quadrant

/-!
# A uniform family for the lower bounds
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

namespace Sharp

variable {d : ℕ} {q t : ℝ}

private lemma first_lower (hq : 1 < q) :
    lossFactor q / 2 ≤ (2*q-1)/(2*q-1-1) := by
  have ha := sub_pos.mpr hq
  rw [lossFactor,show q/(q-1)/2=q/((q-1)*2) by field_simp,show 2*q-1-1=(q-1)*2 by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma moment_upper (hq : 1 < q) :
    (2*q-1)/(2*q-1-q) ≤ 2*lossFactor q := by
  rw [lossFactor,show 2*q-1-q=q-1 by ring]
  have h := sub_pos.mpr hq
  field_simp
  linarith

theorem examples (hd : 2 ≤ d) (hq : 1 < q) (ht : 0 < t) :
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Tails μ q (t^q) ∧ Tails ν q (t^q) ∧
      Integrable (fun x : Space d => ‖x‖^q) μ ∧ Integrable (fun x : Space d => ‖x‖^q) ν ∧
      (∫ x, ‖x‖^q ∂μ) ≤ t^q * (2 * lossFactor q) ∧
      (∫ x, ‖x‖^q ∂ν) ≤ t^q * (2 * lossFactor q) ∧
      peak μ ν ≤ 4*t ∧ t * lossFactor q / 8 ≤ transport μ ν := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have : NeZero d := ⟨by omega⟩
  have hs : q < 2*q-1 := by linarith
  have h := fan_controlled hq hs ht (axis_norm i).le (axis_norm j).le
  have k := fan_controlled hq hs ht (u := -axis i) (v := -axis j) (by simp) (by simp)
  have he := mul_le_mul_of_nonneg_left (moment_upper hq) (by positivity : 0 ≤ t^q)
  refine ⟨_,_,h.prob,k.prob,h.tail,k.tail,h.int,k.int,h.bound.trans he,k.bound.trans he,
    fan_peak (hq.trans hs) ht (axis_norm i).le (axis_norm j).le,?_⟩
  refine le_trans ?_ (fan_transport hij hq hs ht)
  linarith [mul_le_mul_of_nonneg_left (first_lower hq) ht.le]

/-- On the unit moment class, the full distance stays bounded away from zero while
even the largest projected first distance can be as small as twice 1/q′. -/
theorem sharp_moment (hd : 2 ≤ d) (hq : 1 < q) :
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : Space d => ‖x‖^q) μ ∧ Integrable (fun x : Space d => ‖x‖^q) ν ∧
      (∫ x, ‖x‖^q ∂μ) ≤ 1 ∧ (∫ x, ‖x‖^q ∂ν) ≤ 1 ∧
      peak μ ν ≤ 2 / lossFactor q ∧ 1/16 ≤ transport μ ν := by
  have hg := loss_ge hq
  have hl : 0 < lossFactor q := by linarith
  let t := (2 * lossFactor q)⁻¹
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨μ,ν,hμ,hν,_,_,hi,hj,ha,hb,hp,hw⟩ := examples hd hq ht
  have ht' : t ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by linarith)
  have he : t^q * (2 * lossFactor q) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one ht.le ht' hq.le)
      (by positivity : 0 ≤ 2 * lossFactor q)).trans_eq (inv_mul_cancel₀ (by positivity))
  refine ⟨μ,ν,hμ,hν,hi,hj,ha.trans he,hb.trans he,hp.trans_eq ?_,le_trans ?_ hw⟩
  · unfold t
    ring
  unfold t
  field_simp
  norm_num

/-- On the weak unit class, the full distance can grow linearly in q′ with
uniformly bounded projected first distances. -/
theorem sharp_weak (hd : 2 ≤ d) (hq : 1 < q) :
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Tails μ q 1 ∧ Tails ν q 1 ∧ peak μ ν ≤ 4 ∧ lossFactor q / 8 ≤ transport μ ν := by
  obtain ⟨μ,ν,hμ,hν,ha,hb,_,_,_,_,hp,hw⟩ := examples hd hq one_pos
  simp only [Real.one_rpow,one_mul,mul_one] at ha hb hp hw
  exact ⟨μ,ν,hμ,hν,ha,hb,hp,hw⟩

end Sharp

end TruthMines.CramerWold
