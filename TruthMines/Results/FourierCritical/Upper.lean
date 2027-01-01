module

public import TruthMines.Results.FourierCritical.Sum
public import TruthMines.Results.MomentSlicing.LiftMoment

/-!
# Strong critical transport by simultaneous tail and moment control
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport

variable {d : ℕ} [NeZero d] {p q s K B D L C : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma paid {γ : Measure (Disk d × Disk d)} [IsProbabilityMeasure γ]
    (hs : 0 < s) (hq : s < q) (hL : 0 < L) (hb : 1 ≤ B)
    (hμ : Tails μ q 1) (hν : Tails ν q 1)
    (hl : γ.fst = trunc μ L) (hr : γ.snd = trunc ν L)
    (hh : ∫ z, dist z.1 z.2 ^ s ∂γ ≤ C * (B/L^q)) :
    Integrable (fun z => dist z.1 z.2 ^ s) (liftPlan μ ν L γ) ∧
    ∫ z, dist z.1 z.2 ^ s ∂liftPlan μ ν L γ ≤
      (C + tailFactor s q) * (B * L^(s-q)) := by
  obtain ⟨hi,he⟩ := lift_moment hL hs hq hμ hν hl hr
  have ha := le_mul_of_one_le_left (Real.rpow_nonneg hL.le (s-q)) hb
  refine ⟨hi,he.trans <| (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
    (mul_le_mul_of_nonneg_left ha (tailFactor_pos hs hq).le)).trans_eq ?_⟩
  rw [Real.rpow_sub hL]
  ring

/-- Uniform in the discrepancy D and the moment budget B, throughout the
range from one up to log(1/D). Only the mean square on each sphere in
frequency space is constrained. -/
theorem upper (d : ℕ) [NeZero d] (hp : 1 ≤ p) (hq : p < q) :
    let s := Scaling.point p (loss d) q
    ∃ C : ℝ, 0 < C ∧
    ∀ {D B : ℝ}, Regime D B →
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    Available μ q D B → Available ν q D B → Angular μ ν p D →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2 ^ s) η ∧
      ∫ z, dist z.1 z.2 ^ s ∂η ≤ C * rate (loss d) q D B := by
  intro s
  have A := parameters d hp hq
  have hs : 1 < s := hp.trans_lt A.point_gt
  have hs' := zero_lt_one.trans hs
  obtain ⟨J,hJ,hK⟩ := decay_bound (𝓕 (kernel (bell d))) p
  let K := cost d p J
  have hk : 0 < K := cost_pos d p hJ
  refine ⟨powerFactor s * sumFactor p q K + tailFactor s q,
    add_pos (mul_pos (powerFactor_pos s) (sumFactor_pos p q hk))
      (tailFactor_pos hs' A.point_lt),?_⟩
  intro D B h μ ν _ _ hμ hν hd
  let L := splitAt p q D B
  have hL : 0 < L := h.split_pos p q
  obtain ⟨γ,hγ,hl,hr,he⟩ := (scale_prices A hd hJ hK hL).plan hs.le
    (fun N => sum_prices A h hμ hν hk (N+1))
  rw [← mul_assoc] at he
  refine ⟨_,lift_prob ..,lift_left μ ν L γ hl,lift_right μ ν L γ hr,?_⟩
  rw [← h.optimized A]
  exact paid hs' A.point_lt hL h.one hμ.tail hν.tail hl hr he

end TruthMines.FourierCritical
