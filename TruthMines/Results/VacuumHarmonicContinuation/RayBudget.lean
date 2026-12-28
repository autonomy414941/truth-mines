module

public import TruthMines.Results.VacuumHarmonicContinuation.CausalLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control of the connection integral along each ray -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {R Λ t s r B : ℝ} {x y : Vec3} {f : ℝ → ℝ}
def pathK (Λ B : ℝ) := Real.exp (trackK Λ * (gapK Λ * (2*B)))

theorem pathK_pos (Λ B : ℝ) : 0 < pathK Λ B := Real.exp_pos _

namespace Data

variable (b : Data g U R Λ f)
include b

theorem offset_deriv {p : V} (hp : p ∈ outer R) :
    DifferentiableAt ℝ (offset g R f) p :=
  ((along_lapse b.geo (b.mem hp) (b.lapse_pos hp) 0).add
    (time_rate g b.loss.cont ⟨hp.1,hp.2.1⟩ 0)).diff

theorem offset_gap {p : V} (hp : p ∈ outer R) {v : Direction}
    (hv : v 0 = 1) (hc : causal (g p) v) :
    mag g 2 p ≤ gapK Λ * slope v (offset g R f) p := by
  have h1 := b.causal_gap p hp v hc
  rw [hv,mul_one,mul_one] at h1
  have he : slope v (offset g R f) p = slope v (logN g) p + f (p 0) := by
    have hd (i : Idx) : derivAlong g p i (offset g R f) =
        derivAlong g p i (logN g) + adapted g p i 0 * f (p 0) :=
      ((show Rate g p i (logN g) _ from
        ⟨(along_lapse b.geo (b.mem hp) (b.lapse_pos hp) i).regular,rfl⟩).add
        (time_rate g b.loss.cont ⟨hp.1,hp.2.1⟩ i)).rate
    rw [slope_frame b.geo (b.mem hp),slope_frame b.geo (b.mem hp)]
    simp only [hd,mul_add,Finset.sum_add_distrib,
      ← mul_assoc (frameVec g p v _) (adapted g p _ 0),← Finset.sum_mul]
    have hu : (∑ i, frameVec g p v i * adapted g p i 0) = 1 :=
      (b.geo.recover (b.mem hp) v 0).symm.trans hv
    rw [hu,one_mul]
  rwa [he]

theorem ray_growth (hB : boundedOffset g R f B)
    (hr : Reach R t r) (hx : x ∈ ball t) (hy : y ∈ disk) (hs : s ∈ Icc 0 r) :
    rayFactor (trackK Λ) (pathMag g 2 Λ t x y) s ≤ pathK Λ B := by
  let P := track Λ t x y
  let G (u : ℝ) := -(gapK Λ * offset g R f (P u))
  have he (u : ℝ) (hu : u ∈ Icc 0 s) : P u ∈ outer R :=
    track_mem b.big hr hx hy (Icc_subset_Icc_right hs.2 hu)
  have hd (u : ℝ) (hu : u ∈ Icc 0 s) :
      ∃ v, HasDerivAt G v u ∧ pathMag g 2 Λ t x y u ≤ v := by
    have hu' := he u hu
    have hd' := track_deriv (b.offset_deriv hu')
    refine ⟨_,(hd'.const_mul (gapK Λ)).neg,?_⟩
    rw [mul_neg,neg_neg]
    exact b.offset_gap hu' (travel_time _ _) (b.toPatch.travel_causal hu' hy)
  have hg : ContinuousOn G (Icc 0 s) := fun u hu =>
    (hd u hu).choose_spec.1.continuousAt.continuousWithinAt
  have hc : ContinuousOn (pathMag g 2 Λ t x y) (Icc 0 s) :=
    (mag_cont b.geo 2).comp (f := P)
      (track_cont continuousOn_const continuousOn_const continuousOn_id)
      fun u hu => b.mem (he u hu)
  have hi := Past.gain hs.1 hg hc fun u hu => hd u (Ioo_subset_Icc_self hu)
  have hk : 0 ≤ gapK Λ := zero_le_one.trans ((by norm_num : (1:ℝ) ≤ 4).trans b.gap_big)
  apply Real.exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_left (hi.trans ?_) (zero_le_one.trans (track_big b.pos).1)
  have h0 := abs_le.mp (hB _ (he _ (left_mem_Icc.mpr hs.1)))
  have h1 := abs_le.mp (hB _ (he _ (right_mem_Icc.mpr hs.1)))
  unfold G
  linarith only [mul_le_mul_of_nonneg_left h0.2 hk,mul_le_mul_of_nonneg_left h1.1 hk]

end Data

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
