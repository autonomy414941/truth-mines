module

public import TruthMines.Results.FourierCritical.Families
public import TruthMines.Results.FourierCritical.Dilution

/-!
# The critical cost cannot be reduced anywhere in the joint range
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport

open Examples SlicingSharpness

variable {p q : ℝ}

/-- The lower examples have compact support and ordinary q-moments at most B,
even at the largest budget. Every frequency obeys the pointwise constraint. -/
theorem lower (d : ℕ) [NeZero d] (hp : 1 ≤ p) (hq : p < q) :
    let s := Scaling.point p (loss d) q
    ∃ c : ℝ, 0 < c ∧
    ∀ {D B : ℝ}, Regime D B → 4*q ≤ depth D →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∃ R, Inside μ R ∧ Inside ν R) ∧ Tails μ q 1 ∧ Tails ν q 1 ∧
      (Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ B) ∧
      (Integrable (fun x => ‖x‖^q) ν ∧ ∫ x, ‖x‖^q ∂ν ≤ B) ∧
      Uniform μ ν p D ∧
      ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ s) γ ∧
        c * rate (loss d) q D B ≤ ∫ z, dist z.1 z.2 ^ s ∂γ := by
  intro s
  have P := parameters d hp hq
  have hs : 0 < s := P.pos.trans P.point_gt
  have hw := Sharp.spacing_pos d ⌈p⌉₊
  have hq' := P.pos.trans hq
  have hc := share_pos_of_pos hq'
  have hv := divisor_pos q
  refine ⟨Sharp.spacing d ⌈p⌉₊ ^ s * share q / (4*q*divisor q),by positivity,?_⟩
  intro D B h hD
  have G : Grid p (loss d) q (shareError D B) (Examples.length q D) :=
    ⟨hp,P.loss,hq.le,shareError_pos h,feasible hp hq h⟩
  obtain ⟨μ,ν,hμ,hν,hx,hy,hu,hv',hm,hn,hf,he⟩ :=
    G.pair (portion_cap h q) hs (fun i _ => (G.moment i).ge)
  have ht := portion_tail h q
  have hm' := portion_moment h P.above
  refine ⟨μ,ν,hμ,hν,⟨_,hx,hy⟩,Weak.mono hu ht,Weak.mono hv' ht,
    ⟨hm.1,hm.2.trans hm'⟩,⟨hn.1,hn.2.trans hm'⟩,⟨h.pos.le,fun ξ => ?_⟩,?_⟩
  · exact (hf.2 ξ).trans (mul_le_mul_of_nonneg_right (portion_error h q)
      (Real.rpow_nonneg (norm_nonneg ξ) _))
  intro γ hγ hl hr
  obtain ⟨hi,hlow⟩ := he γ hγ hl hr
  have hE := shareError_pos h
  refine ⟨hi,le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (portion_total h P.above hD)
    (by positivity : 0 ≤ Sharp.spacing d ⌈p⌉₊ ^ s * (share q *
      shareError D B ^ Scaling.weight (loss d) q))).trans hlow)⟩
  rw [← portion_rate h]
  ring

end TruthMines.FourierCritical
