module

public import TruthMines.Results.AngularMoments.Average
public import TruthMines.Results.AngularMoments.PowerSum
public import TruthMines.Results.FourierCritical.Families

/-!
# Moving copies of the fan onto separated annuli
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

open TruthMines.FourierCritical.Examples
open TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.SlicingSharpness hiding axis tilt
open Fan (Model signal spacingFactor cost)

variable {d n i j N : ℕ} {a s t u x y r β m q K L B D R C : ℝ}
variable [NeZero d] {U : ℕ → Pair d} {E : ℝ}

structure Annuli (U : ℕ → Pair d) (r q E : ℝ) (N : ℕ) : Prop
    extends Grid 1 (spatial d r) q E N where
  model : ∀ i < N, Model (U i) (meshSize 1 (spatial d r) q E i)

theorem choose_annuli (A : Setting d r q) (G : Grid 1 (spatial d r) q E N) :
    ∃ U : ℕ → Pair d, Annuli U r q E N := by
  have he (i : ℕ) := Fan.exists_model (show 1 < d by have := A.dim; omega)
    (lt_min (G.size_pos i) one_pos) (min_le_right ..)
  choose U hU using he
  refine ⟨U,G,fun i hi => ?_⟩
  simpa only [min_eq_left (G.size_le hi)] using hU i

namespace Annuli

variable (H : Annuli U r q E N)

include H

lemma left : Bounded (fun i => (U i).l) N := fun i hi => (H.model i hi).placed.left

lemma right : Bounded (fun i => (U i).r) N := fun i hi => (H.model i hi).placed.right

lemma away (hi : i < N) {x : Space d} (hx : x ∈ (move i (U i).l).region) :
    spacingFactor d * physical 1 (spatial d r) q E i ≤ infDist x (targetSet U N) := by
  refine away_of_placed (r := meshSize 1 (spatial d r) q E)
    (c := spacingFactor d) (fun j hj => (H.model j hj).placed) hi ?_ hx
  exact (mul_le_of_le_one_left (H.physical_pos i).le (Fan.shrink_le _)).trans
    (mul_le_of_le_one_right (radius_pos' i).le (H.size_le hi))

lemma lower (A : Setting d r q) (ht : t ∈ Icc (0:ℝ) 1) {γ : Measure (Space d × Space d)}
    [IsProbabilityMeasure γ] (hl : γ.fst = blend (fun i => (U i).l) q t N)
    (hr : γ.snd = blend (fun i => (U i).r) q t N) :
    let s := critical d r q
    Integrable (fun z => dist z.1 z.2 ^ s) γ ∧
    (t * N) * (spacingFactor d ^ s * (share q * E^Scaling.weight (spatial d r) q)) ≤
      ∫ z, dist z.1 z.2 ^ s ∂γ := by
  have hs := zero_lt_one.trans A.critical_gt
  exact blend_cost H.left H.right hs (source_bound H.left H.q_pos
    (show 0 < spacingFactor d from Fan.shrink_pos _) H.physical_pos
    (fun hi _ hx => H.away hi hx) ht hs (fun j _ => (H.moment j).ge)) hl hr

end Annuli

end TruthMines.AngularMoments
