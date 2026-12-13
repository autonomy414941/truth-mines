module

public import TruthMines.WeightedFourier.Funding

/-!
# One compact plan with a bound uniform in the profile
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open Finset

variable {d k : ℕ} [NeZero d] {p D F B K : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {W : Profile}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma Cut.schedule_sum (C : Cut W (loss d / p) D F k) (hp : 0 < p) (hD : 0 < D)
    (hμ : W.Fits p μ) (hν : W.Fits p ν) (hK : 0 < K) (N : ℕ) :
    (∑ i ∈ range (N+1), schedule W μ ν p D F K k i * scale (i+1)^p) ≤
      estimate p (loss d) K * F / radius k ^ p := by
  have hr := radius_pos' k
  rw [le_div_iff₀ (by positivity),Finset.sum_mul]
  refine le_trans (le_of_eq ?_) (C.price_sum hp (half_pos d) hK hD hμ hν hr N)
  refine sum_congr rfl fun i _ => ?_
  have hi := scale_pos (i+1)
  rw [schedule,size,Real.mul_rpow hr.le hi.le,mul_assoc,mul_comm (scale (i+1)^p),
    div_mul_cancel₀ _ (by positivity)]

theorem Cut.compact (C : Cut W (loss d / p) D F k) (hp : 1 ≤ p) (hD : 0 < D)
    (hμ : W.Fits p μ) (hν : W.Fits p ν) (h : Angular μ ν p D) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay p ξ) :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = trunc μ (radius k) ∧ γ.snd = trunc ν (radius k) ∧
      radius k ^ p * (∫ z, dist z.1 z.2 ^ p ∂γ) ≤
        powerFactor p * estimate p (loss d) (cost d p B) * F := by
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨γ,hγ,hl,hr,he⟩ := (C.scales hp' hD hμ hν h hB hK).plan hp
    (C.schedule_sum hp' hD hμ hν (cost_pos _ _ hB))
  have hk := radius_pos' k
  refine ⟨γ,hγ,hl,hr,(mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_⟩
  field_simp

end TruthMines.WeightedFourier
