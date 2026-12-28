module

public import TruthMines.Results.VacuumHarmonicContinuation.TraceRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transport bounds for the tensor lengths along causal lines -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

theorem mag_sq_rate (h : Region g U) (hp : p ∈ U) (r : ℕ) (d : Idx) :
    Rate g p d (fun q => mag g r q ^ 2) (2 * ip (T g r p) (delta g r p d)) :=
  (spinT h hp r d).sq h hp

theorem normal_sq_rate (h : Region g U) (hp : p ∈ U) (d : Idx) :
    Rate g p d (fun q => normalMag g q ^ 2)
      (2 * ip (row (T g 3 p) 0) (row (delta g 3 p d) 0)) :=
  (spinT h hp 3 d).time.sq h hp

namespace Patch

variable {R Λ : ℝ} (b : Patch g U R Λ) (hp : p ∈ outer R)
include b hp
variable {v : Direction} (hv : v 0 = 1) (hc : causal (g p) v)
include hv hc

theorem speed_mag (r : ℕ) :
    |slope v (fun q => mag g r q ^ 2) p| ≤
      4 * (Λ * (2 * (mag g r p *
        (mag g (r+1) p + 2^r * (r*(4*(Λ*mag g 2 p * mag g r p))))))) := by
  apply b.transfer hp hv hc
  intro d
  rw [(mag_sq_rate b.geo (b.mem hp) r d).rate]
  refine bound_mul (by norm_num) ((ip_size _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left (delta_bound b.geo (b.mem hp) (b.lapse_pos hp)
    (b.upper hp) r d) (size_nn _)

theorem speed_Y :
    |slope v (fun q => mag g 2 q ^ 2) p| ≤
      mag g 2 p * (trackK Λ * (normalMag g p + access g p)) := by
  refine (b.speed_mag hp hv hc 2).trans ?_
  have hl := b.pos
  have hy := mag_nn g 2 p
  have hk : 0 ≤ normalMag g p := size_nn _
  have hf := side_nn (T g 3 p)
  have hs := mul_le_mul_of_nonneg_left (split_mag g p)
    (show 0 ≤ 8*Λ*mag g 2 p by positivity)
  push_cast
  have he : 0 ≤ mag g 2 p * (trackK Λ * (normalMag g p + access g p)) -
      4*(Λ*(2*(mag g 2 p*(normalMag g p + side (T g 3 p) +
        32*Λ*mag g 2 p^2)))) := by
    unfold trackK access
    ring_nf
    positivity
  linarith only [he,hs]

theorem speed_K :
    |slope v (fun q => normalMag g q ^ 2) p| ≤
      normalMag g p * (trackK Λ * sourceJ g p) := by
  let x := mag g 4 p + 96*Λ*mag g 2 p*mag g 3 p
  have he (d : Idx) : size (row (delta g 3 p d) 0) ≤ x := by
    refine (cut_size _ _).trans <| (delta_bound b.geo (b.mem hp)
      (b.lapse_pos hp) (b.upper hp) 3 d).trans_eq ?_
    unfold x
    push_cast
    ring
  have hd (d : Idx) : |derivAlong g p d (fun q => normalMag g q ^ 2)| ≤
      2 * (normalMag g p * x) := by
    rw [(normal_sq_rate b.geo (b.mem hp) d).rate]
    exact bound_mul (by norm_num) ((ip_size _ _).trans
      (mul_le_mul_of_nonneg_left (he d) (size_nn _)))
  refine (b.transfer hp hv hc hd).trans ?_
  have hl := b.pos
  have hy := mag_nn g 2 p
  have hs := mag_nn g 3 p
  have hj := mag_nn g 4 p
  have hk : 0 ≤ normalMag g p := size_nn _
  apply sub_nonneg.mp
  unfold trackK sourceJ x
  ring_nf
  positivity

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
