module

public import TruthMines.Results.SphericalCoupling.Layer

/-!
# Disintegration as translated line profiles
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open scoped InnerProductSpace

variable {d : ℕ} {V : Submodule ℝ (Space d)} {e : Space d}

namespace Axis

variable (a : Axis V e)

include a

lemma scalar_bound (k : Orth d) (y : Space d) :
    |Chart.scalar e k y| ≤ ‖y‖ := by
  refine (abs_real_inner_le_norm y (turn k e)).trans_eq ?_
  rw [(turn _).norm_map,a.hu,mul_one]

lemma layer_eq {f : Test d} (hf : vanishes f 4) (k : Orth d) (t : ℝ) :
    layer V e f k t = ∫ z : V, f (turn k ((z:Space d)+t • e)) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  simp only [mem_closedBall, dist_zero_right, not_le] at hz
  apply hf
  rw [(turn _).norm_map]
  nlinarith [a.norm t z,norm_nonneg ((z:Space d)+t • e),sq_nonneg t]

lemma translated {f : Test d} (hf : vanishes f 4) (y : Space d) (t : ℝ) :
    (∫ b : Frames V, f (y + turn b.1 ((b.2:Space d)+ t • e)) ∂bundle V) =
      ∫ k, layer V e f k (Chart.scalar e k y+t) ∂orthHaar d := by
  unfold bundle
  rw [← integral_integral (μ := orthHaar d) (ν := (volume : Measure V))
    (plane_int V hf y (t • e))]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [a.layer_eq hf]
  have ht := translate_plane V (back k y) (fun u => f (turn k (u+t • e)))
  rw [a.proj] at ht
  simp only [add_smul,add_assoc] at ht ⊢
  refine Eq.trans ?_ ht
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_add,turn_back]
  abel_nf

lemma fiber_layer {f : Test d} (hf : vanishes f 4) (y : Space d) :
    fiber V f y = ∫ k, layer V e f k (Chart.scalar e k y) ∂orthHaar d := by
  simpa only [fiber,shift,zero_smul,add_zero] using a.translated hf y 0

lemma orbit_layer [NeZero d] {f : Test d} (hf : vanishes f 4) (y : Space d)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ z : V, orbit (offset y f) (s + ‖z‖^2)) =
      ∫ k, layer V e f k (Chart.scalar e k y+√s) ∂orthHaar d := by
  have he := a.translated hf y (√s)
  rwa [orbit_plane V hf, map_smul,Submodule.starProjection_eq_self_iff.mpr a.mem,norm_smul,
    a.hu,Real.norm_of_nonneg (sqrt_nonneg s), mul_one,sq_sqrt hs] at he

end Axis

end TruthMines.SphericalCoupling
