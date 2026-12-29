module

public import TruthMines.Results.VacuumHarmonicContinuation.MeanBounds
public import TruthMines.Results.VacuumHarmonicContinuation.MeanKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Pointwise third derivative with constants independent of the prefix -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s r B T' A k : ℝ}
  {x y : Vec3} {f : ℝ → ℝ}

def thirdK (Λ B C : ℝ) :=
  (pathK Λ B * (ballK Λ * C + trackK Λ * ballK Λ) +
    pathK Λ B * trackK Λ^2 * (2*ballK Λ)) / diskVol

def ZoomBound (g : Sym2Field4) (R C : ℝ) (j m : ℕ) : Prop :=
  ∀ ⦃T' A : ℝ⦄, Capacity g R T' A → ∀ ⦃p : V⦄, p ∈ strip R T' →
    0 < depth p → ∀ ⦃k : ℝ⦄, Scale A (depth p) k → mag g j p ≤ C*k^m

namespace Data
variable (b : Data g U R Λ f)
include b

theorem third_late (hB : boundedOffset g R f B) {C : ℝ} (hc : 1 ≤ C)
    (hC : ∀ t ∈ times R, squareCost g 3 t ≤ C)
    (ha : Capacity g R T' A) (ht : t ≤ T') (hx : x ∈ ball t)
    (hd : 0 < depth (point t x)) (hk : Scale A (depth (point t x)) k)
    (hr : Reach R t (span k)) :
    mag g 3 (point t x) ≤ thirdK Λ B C*k^3 := by
  have he := right_mem_Ioc.mpr hr.radius
  have hl := b.mean_low hr hx hd hc hC he
  have hj := b.mean_fourth hr hx hd ha ht hk he
  have hu := short_kernel hk.pos (b.mean_cont hr hx 5)
    (fun _ hs => b.mean_fifth hr hx hd ha ht hk hs)
  rw [span_decay hk.pos] at hl hj
  have hn := (pathK_pos Λ B).le
  have hm := zero_le_one.trans (track_big b.pos).1
  apply le_of_mul_le_mul_left _ disk_pos
  refine (b.mean_S hB hr hx).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hl
      (mul_le_mul_of_nonneg_left hj (mul_nonneg hm hr.radius.le))) hn)
    (mul_le_mul_of_nonneg_left hu (mul_nonneg hn (sq_nonneg _)))).trans_eq ?_)
  have hp := hk.pos
  have hv := disk_pos
  unfold thirdK span
  field_simp

theorem third_bound : ∃ C : ℝ, 1 ≤ C ∧ ZoomBound g R C 3 3 := by
  obtain ⟨B,_,hB⟩ := b.offset_bound
  obtain ⟨C,hc,hC⟩ := b.low_square
  obtain ⟨E,he,hE⟩ := b.first_bound 3
  refine ⟨max E (thirdK Λ B C),he.trans (le_max_left _ _),?_⟩
  intro T' A ha p hp hd k hk
  rcases le_total (p 0) (-R/2) with h|h
  · exact (hE _ ⟨hp.1,h⟩).trans ((le_max_left _ _).trans (le_mul_of_one_le_right
      (zero_le_one.trans (he.trans (le_max_left _ _))) (one_le_pow₀ hk.big)))
  have hs := hk.short ha.large hd (depth_le hp.1)
  have hr : Reach R (p 0) (span k) := ⟨hp.1.2.1,span_pos hk.pos,by linarith⟩
  have hl := b.third_late hB hc hC ha hp.2 (x := space p)
    (ball_iff.mpr hp.1.2.2) (by rwa [point_self]) (by rwa [point_self]) hr
  rw [point_self] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hk.pos.le _))

end Data

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
