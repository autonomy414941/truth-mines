module

public import TruthMines.Core.Analysis.TransportDual.Fourier.CarrierCost
public import TruthMines.Core.Analysis.TransportDual.Fourier.Means
public import TruthMines.Core.Analysis.TransportDual.BoundedSupport

/-!
# Sharpness on the unit ball, even with pointwise Fourier data
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.Core.Analysis.FourierTransport

open TruthMines.Core.Analysis.SlicedTransport

open TruthMines.Core.Analysis.FourierTransport.Sharp

variable {p : ℝ}

/-- For every sufficiently small discrepancy budget, one compact pair forces
all positive transport moments and even the essential minimum separation. -/
theorem sharp_examples (d : ℕ) [NeZero d] (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 0 < D → D ≤ 1 →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1) ∧ (∀ᵐ x ∂ν, ‖x‖ ≤ 1) ∧ Uniform μ ν p D ∧
      ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η → η.fst = μ → η.snd = ν →
        (∀ᵐ z ∂η, c * D^((loss d+p)⁻¹) ≤ dist z.1 z.2) ∧
        ∀ t : ℝ, 0 < t → Integrable (fun z => dist z.1 z.2 ^ t) η ∧
          c^t * D^(t/(loss d+p)) ≤ ∫ z, dist z.1 z.2 ^ t ∂η := by
  have hc := separation_pos d p
  refine ⟨_,hc,fun D hD hu => ?_⟩
  obtain ⟨U,hU,h⟩ := obstruction d hp hD hu
  refine ⟨_,_,U.l.prob,U.r.prob,hU.inside.1,hU.inside.2,h,fun η hη hl hr => ?_⟩
  refine ⟨(hU.ae hl hr).mono fun _ h' => h'.1,fun t ht => ?_⟩
  have he := hU.cost (by positivity) hl hr ht
  rwa [Real.mul_rpow hc.le (by positivity),← Real.rpow_mul hD.le,
    inv_mul_eq_div] at he

/-- Sharp lower bound for the squared cost under common barycentre and
unit support, uniformly over all probability couplings. -/
theorem quadratic_lower (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 0 < D → D ≤ 1 →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1) ∧ (∀ᵐ x ∂ν, ‖x‖ ≤ 1) ∧
      (∫ x, x ∂μ) = (∫ x, x ∂ν) ∧ fourierDistance μ ν 2 ≤ D ∧
      ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η → η.fst = μ → η.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ (2:ℕ)) η ∧
        c * D^(4/(4+d:ℝ)) ≤ ∫ z, dist z.1 z.2 ^ (2:ℕ) ∂η := by
  obtain ⟨c,hc,h⟩ := sharp_examples d (by norm_num : (0:ℝ) < 2)
  refine ⟨c^2,by positivity,fun D hD hu => ?_⟩
  obtain ⟨μ,ν,hμ,hν,hi,hj,he,ha⟩ := h D hD hu
  have h₁ : Second μ := TruthMines.Core.Analysis.SlicedTransport.Inside.int hi (by fun_prop)
  have h₂ : Second ν := TruthMines.Core.Analysis.SlicedTransport.Inside.int hj (by fun_prop)
  refine ⟨μ,ν,hμ,hν,hi,hj,he.same_mean h₁ h₂,he.le,fun η hη hl hr => ?_⟩
  have ht : 2 / (loss d + 2) = 4/(4+d:ℝ) := by unfold loss; field_simp; ring
  simpa only [Real.rpow_two,ht] using (ha η hη hl hr).2 2 (by norm_num)

end TruthMines.FourierTransport
