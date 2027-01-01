module

public import TruthMines.Results.WeightedFourier.Funding

/-!
# One compact plan with a bound uniform in the profile
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos size)
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical
open Finset

variable {d k : ℕ} [NeZero d] {p D F B K : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {W : Profile}

omit [NeZero d] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma allowance_sum {v : ℝ → ℝ} {N : ℕ} {A : ℝ}
    (h : (∑ i ∈ range (N+1), W.rate μ ν p F v (size (radius k) i)) ≤ A * F) :
    (∑ i ∈ range (N+1), allowance W μ ν p F k v i * scale (i+1)^p) ≤
      A * F / radius k ^ p := by
  have hr := radius_pos' k
  rw [le_div_iff₀ (by positivity),Finset.sum_mul]
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun i _ => ?_
  have hi := scale_pos (i+1)
  rw [allowance,size,Real.mul_rpow hr.le hi.le,mul_assoc,mul_comm (scale (i+1)^p),
    div_mul_cancel₀ _ (by positivity)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma Cut.schedule_sum (C : Cut W (loss d / p) D F k) (hp : 0 < p) (hD : 0 < D)
    (hμ : W.Fits p μ) (hν : W.Fits p ν) (hK : 0 < K) (N : ℕ) :
    (∑ i ∈ range (N+1), schedule W μ ν p D F K k i * scale (i+1)^p) ≤
      estimate p (loss d) K * F / radius k ^ p := by
  exact allowance_sum (C.price_sum hp (half_pos d) hK hD hμ hν (radius_pos' k) N)

theorem compact_of_schedule {seq : ℕ → ℝ} {A : ℝ} (hp : 1 ≤ p)
    (hs : ScaleBounds (averaging d) (trunc μ (radius k)) (trunc ν (radius k)) seq)
    (hb : ∀ N, (∑ i ∈ range (N+1), seq i * scale (i+1)^p) ≤ A * F / radius k ^ p) :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = trunc μ (radius k) ∧ γ.snd = trunc ν (radius k) ∧
      radius k ^ p * (∫ z, dist z.1 z.2 ^ p ∂γ) ≤ powerFactor p * A * F := by
  obtain ⟨γ,hγ,hl,hr,he⟩ := hs.plan hp hb
  have hk := radius_pos' k
  refine ⟨γ,hγ,hl,hr,(mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_⟩
  field_simp

theorem Cut.compact (C : Cut W (loss d / p) D F k) (hp : 1 ≤ p) (hD : 0 < D)
    (hμ : W.Fits p μ) (hν : W.Fits p ν) (h : Angular μ ν p D) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay p ξ) :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = trunc μ (radius k) ∧ γ.snd = trunc ν (radius k) ∧
      radius k ^ p * (∫ z, dist z.1 z.2 ^ p ∂γ) ≤
        powerFactor p * estimate p (loss d) (cost d p B) * F := by
  have hp' := zero_lt_one.trans_le hp
  exact compact_of_schedule hp (C.scales hp' hD hμ hν h hB hK)
    (C.schedule_sum hp' hD hμ hν (cost_pos _ _ hB))

end TruthMines.WeightedFourier
