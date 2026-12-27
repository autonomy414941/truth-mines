module

public import TruthMines.Results.VacuumHarmonicContinuation.DepthRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Spatial and backward-segment bounds on the distance weight -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s : ℝ} {x y : Vec3}
theorem spatial_metric (g : Sym2Field4) (p : V) {v : Direction} (h : v 0 = 0) :
    dotProduct v ((g p).mulVec v) =
      dotProduct (fun i => velocity v i)
        ((spatial (g p)).mulVec (fun i => velocity v i)) := by
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_succ,h,zero_mul,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  change v i.succ * (∑ j, g p i.succ j * v j) = v i.succ * (∑ j : J, g p i.succ j.succ * v j.succ)
  rw [Fin.sum_univ_succ (n := 3),h,mul_zero,zero_add]

namespace Patch
variable (b : Patch g U R Λ)
include b

theorem frame_length (hp : p ∈ outer R) (i : J) :
    ‖velocity (adapted g p i.succ)‖ ≤ Λ := by
  have he := b.geo.ortho p (b.mem hp) i.succ i.succ
  have hv : adapted g p i.succ 0 = 0 := by simp [frame_time]
  rw [spatial_metric _ _ hv] at he
  have hl := (b.margin.lengths p hp (velocity (adapted g p i.succ))).1
  rw [he,minkowskiMetric4,Matrix.diagonal_apply_eq,ite_eq_right (Fin.succ_ne_zero _),
    inv_mul_le_iff₀ b.pos,mul_one] at hl
  apply (sq_le_sq₀ (norm_nonneg _) b.pos.le).mp
  exact hl.trans (by nlinarith only [b.big])

theorem depth_space (hp : p ∈ outer R) (i : J) :
    |derivAlong g p i.succ depth| ≤ Λ := by
  have hv : adapted g p i.succ 0 = 0 := by simp [frame_time]
  rw [(depth_rate g hp.2.1 _).rate,depth_repr,hv,zero_mul,zero_add,abs_mul,abs_mul,
    abs_inv,abs_of_neg hp.2.1,abs_of_pos (by norm_num : 0 < (1:ℝ)/4)]
  refine (mul_le_mul_of_nonneg_left (radial_bound _ _) (by
    have := neg_pos.mpr hp.2.1
    positivity)).trans ?_
  have ht := neg_pos.mpr hp.2.1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hp.2.2 (by norm_num : (0:ℝ) ≤ 2))
    (b.frame_length hp i) (norm_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
  field_simp [hp.2.1.ne]
  ring

theorem track_depth {r : ℝ} (hr : Reach R t r) (hx : x ∈ ball t)
    (hy : y ∈ disk) (hs : s ∈ Icc 0 r) :
    depth (point t x) + 3/4*s ≤ depth (track Λ t x y s) := by
  have he (v : ℝ) (hv : v ∈ Icc 0 s) :=
    track_mem b.big hr hx hy (Icc_subset_Icc_right hs.2 hv)
  have hd (v : ℝ) (hv : v ∈ Icc 0 s) :=
    track_deriv (Λ := Λ) (t := t) (x := x) (y := y) (s := v)
      (depth_rate g (p := track Λ t x y v) (he v hv).2.1 0).diff
  have hh : (∫ _ in (0:ℝ)..s, (3/4:ℝ)) ≤ depth (track Λ t x y s) -
      depth (track Λ t x y 0) := by
    refine Past.gain (f := fun v => depth (track Λ t x y v)) hs.1
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt) continuousOn_const ?_
    intro v hv
    have hu := Ioo_subset_Icc_self hv
    have hb := b.depth_escape (he v hu) (b.travel_causal (he v hu) hy)
    rw [travel_time] at hb
    exact ⟨_,hd v hu,by linarith only [hb]⟩
  rw [track_start,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  linarith only [hh]

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
