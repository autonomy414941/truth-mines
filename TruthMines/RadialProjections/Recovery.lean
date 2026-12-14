module

public import TruthMines.RadialProjections.Tests

/-!
# A common estimate for the two outputs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss exponent
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n p : ℕ} {q D s A H t : ℝ} {μ ν : Measure (Space d)} {W : Profile}
    {f χ : Space d → ℝ} {M r L : ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Simultaneous control of the full coordinate Zolotarev distance and the cost
of an actual coupling. The test functions can have unbounded lower derivatives. -/
def Recovers (μ ν : Measure (Space d)) (p : ℕ) (T : ℝ) :=
  (∀ f, Coordinate f p → Integrable f μ ∧ Integrable f ν ∧ |gap μ ν f| ≤ T) ∧
    Feasible μ ν p T

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma Recovers.mono (h : Recovers μ ν p A) (ha : A ≤ H) : Recovers μ ν p H := by
  refine ⟨fun f hf => ?_,h.2.mono ha⟩
  obtain ⟨hi,hj,he⟩ := h.1 f hf
  exact ⟨hi,hj,he.trans ha⟩

lemma scaled (d : ℕ) [NeZero d] (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D t A : ℝ} {W : Profile},
      0 < D → 0 < t → 0 ≤ A →
      W.modulus (loss d / p) (D * t^p) ≤ A →
      W.modulus (loss d / p) (p.factorial * (D * t^p)) ≤ A →
      ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        W.Fits p (μ.map (t • ·)) → W.Fits p (ν.map (t • ·)) → Angular μ ν p D →
        Recovers μ ν p (C * A / t^p) := by
  obtain ⟨C,hC,h⟩ := WeightedFourier.upper d (show 1 ≤ (p:ℝ) by exact_mod_cast hp)
  refine ⟨max C (testFactor d p),hC.trans_le (le_max_left ..),?_⟩
  intro D t A W hD ht ha hT hZ μ ν _ _ hμ hν he
  have := dilation_prob μ t
  have := dilation_prob ν t
  have hd := he.dilate ht
  rw [Real.rpow_natCast] at hd
  refine ⟨fun f hf => ?_,?_⟩
  · obtain ⟨hi,hj,hb⟩ := scaled_test hp ht hμ hν (by positivity) hd hZ hf
    exact ⟨hi,hj,hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) ha) (by positivity))⟩
  obtain ⟨γ,hg,hl,hr,hi,hb⟩ := h W (by positivity) hμ hν hd
  simp only [Real.rpow_natCast] at hi hb
  exact Feasible.pull ht ⟨γ,hg,hl,hr,hi,hb.trans ((mul_le_mul_of_nonneg_left hT hC.le).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) ha))⟩

end TruthMines.RadialProjections
