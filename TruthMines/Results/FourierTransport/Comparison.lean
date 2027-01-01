module

public import TruthMines.Results.FourierTransport.Coupling

/-!
# Inverse theorem for Fourier distances under weak moment bounds
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.Core.Analysis.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold


variable {p q : ℝ}

/-- The critical moment has a weak bound. Every other positive moment below q
has a strong bound, all with the same probability coupling. -/
theorem comparison (d : ℕ) [NeZero d] (hp : 1 ≤ p) (hq : p < q) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M D : ℝ},
    Tails μ q M → Tails ν q M → Angular μ ν p D →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Weak η (fun z => dist z.1 z.2) (Scaling.point p (loss d) q)
        (Scaling.weakCost (loss d) q C M D) ∧
      ∀ t : ℝ, 0 < t → t < q → t ≠ Scaling.point p (loss d) q →
        Integrable (fun z => dist z.1 z.2 ^ t) η ∧
        ∫ z, dist z.1 z.2 ^ t ∂η ≤ Scaling.momentCost p (loss d) q C M D t := by
  obtain ⟨B,hB,hK⟩ := decay_bound (𝓕 (kernel (bell d))) p
  have A := parameters d hp hq
  have hC := constant_pos A hB
  refine ⟨_,hC,?_⟩
  intro μ ν _ _ M D hμ hν h
  obtain ⟨η,hη,hl,hr,he⟩ := coupling A h hB hK hμ hν
  exact ⟨η,hη,hl,hr,he,fun _ ht htq hc =>
    A.strong (by fun_prop) (fun _ => dist_nonneg) hC.le (Weak.nonneg hμ) h.nn he
      (distance_tail hμ hν hl hr) ht htq hc⟩

/-- At the order of the Fourier distance the exponent of D in the cost
is 2p/(2p+d), independently of the available tail order. -/
theorem same_order (d : ℕ) [NeZero d] (hp : 1 ≤ p) (hq : p < q) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M D : ℝ},
    Tails μ q M → Tails ν q M → Angular μ ν p D →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2 ^ p) η ∧
      ∫ z, dist z.1 z.2 ^ p ∂η ≤ C * M^((p - p * (2*p/(2*p+d)))/q) * D^(2*p/(2*p+d)) := by
  obtain ⟨C,hC,h⟩ := comparison d hp hq
  have A := parameters d hp hq
  have hv := A.point_gt
  have hu : Scaling.power p (loss d) q p = 2*p/(2*p+d) := by
    rw [Scaling.power,min_eq_left ((A.power_le p).mpr hv.le),TruthMines.Core.Analysis.FourierTransport.loss]
    have := A.pos
    field_simp
    ring
  refine ⟨Scaling.momentFactor (Scaling.point p (loss d) q) C q p,?_,?_⟩
  · rw [Scaling.momentFactor,ite_eq_left hv]
    have := A.pos.trans hv
    have := sub_pos.mpr hv
    positivity
  intro μ ν _ _ M D hμ hν hd
  obtain ⟨η,hη,hl,hr,_,he⟩ := h hμ hν hd
  refine ⟨η,hη,hl,hr,?_⟩
  simpa only [Scaling.momentCost,hu] using he p A.pos hq hv.ne

end TruthMines.FourierTransport
