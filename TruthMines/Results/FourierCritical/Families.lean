module

public import TruthMines.Results.FourierCritical.Carriers
public import TruthMines.Results.FourierCritical.Char
public import TruthMines.Core.Analysis.TransportDual.BoundedSupport

/-!
# Lower bound against all couplings of the assembled laws
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.SlicingSharpness
open TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport

namespace Examples

open TruthMines.Core.Analysis.FourierTransport.Sharp

variable {d N : ℕ} [NeZero d] {p q E s t A : ℝ} {U : ℕ → Pair d}

theorem blend_cost (left : Bounded (fun i => (U i).l) N)
    (right : Bounded (fun i => (U i).r) N)
    (hs : 0 < s) (hA : A ≤ ∫ x, infDist x (targetSet U N) ^ s ∂blend (fun i => (U i).l) q t N)
    {γ : Measure (Space d × Space d)} [IsProbabilityMeasure γ]
    (hl : γ.fst = blend (fun i => (U i).l) q t N)
    (hr : γ.snd = blend (fun i => (U i).r) q t N) :
    Integrable (fun z => dist z.1 z.2 ^ s) γ ∧ A ≤ ∫ z, dist z.1 z.2 ^ s ∂γ := by
  have hc : Continuous (fun x => infDist x (targetSet U N) ^ s) :=
    (Real.continuous_rpow_const hs.le).comp (continuous_infDist_pt _)
  refine Inside.cost_lower (blend_inside left) (blend_inside right)
    hs.le hl hr hc hA ?_
  filter_upwards [target_full (q := q) (t := t) U N] with y hy
  intro x
  exact Real.rpow_le_rpow infDist_nonneg (infDist_le_dist_of_mem hy) hs.le

/-- A uniform floor on the transport cost per layer adds over the entire
family. The spectral budget does not carry a factor N. -/
theorem Grid.pair (G : Grid p (loss d) q E N) (ht : t ∈ Icc (0:ℝ) 1) (hs : 0 < s)
    (hm : ∀ i < N, A ≤ mass q i * physical p (loss d) q E i ^ s) :
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Inside μ (6 * radius N) ∧ Inside ν (6 * radius N) ∧
      Tails μ q (t * 6^q) ∧ Tails ν q (t * 6^q) ∧
      (Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ t * (N * (6:ℝ)^q)) ∧
      (Integrable (fun x => ‖x‖^q) ν ∧ ∫ x, ‖x‖^q ∂ν ≤ t * (N * (6:ℝ)^q)) ∧
      Uniform μ ν p (24*t*E) ∧
      ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ s) γ ∧
        (t * N) * (Sharp.spacing d ⌈p⌉₊ ^ s * A) ≤ ∫ z, dist z.1 z.2 ^ s ∂γ := by
  obtain ⟨U,h⟩ := pack G
  refine ⟨_,_,blend_prob _ N G.q_pos ht,blend_prob _ N G.q_pos ht,
    blend_inside h.left,blend_inside h.right,blend_tails h.left G.q_pos ht.1,
    blend_tails h.right G.q_pos ht.1,blend_moment h.left G.q_pos ht,
    blend_moment h.right G.q_pos ht,h.uniform ht.1,?_⟩
  intro γ hγ hl hr
  exact blend_cost h.left h.right hs (h.source_lower ht hs hm) hl hr

end Examples

end TruthMines.FourierCritical
