module

public import TruthMines.Results.VacuumHarmonicContinuation.ThirdJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The integrable depth exponent for the Hessian -/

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

def secondK (Λ B C D E : ℝ) :=
  (pathK Λ B * (diskVol*E) + pathK Λ B * trackK Λ *
    (diskVol*D + 2*(ballK Λ * C))) / diskVol

theorem Patch.short_S (a : Patch g U R Λ) {D : ℝ} (hD : ZoomBound g R D 3 3)
    (ha : Capacity g R T' A) (ht : t ≤ T') (hx : x ∈ ball t)
    (hd : 0 < depth (point t x)) (hk : Scale A (depth (point t x)) k)
    (hr : Reach R t (span k)) (hs : s ∈ Icc 0 (span k)) :
    mean g 3 Λ t x s ≤ diskVol*D*k^3 := by
  rw [mul_assoc]
  apply a.mean_le hr hx 3 hs
  intro y hy
  have hp := track_mem a.big hr hx hy hs
  have hu : depth (point t x) ≤ depth (track Λ t x y s) :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num : 0 ≤ (3:ℝ)/4) hs.1)).trans
      (a.track_depth hr hx hy hs)
  exact hD ha ⟨hp,(reach_strip hr ht hs).2⟩ (hd.trans_le hu) (hk.mono hd.le hu)

namespace Data
variable (b : Data g U R Λ f)
include b

theorem second_late (hB : boundedOffset g R f B) {C D E : ℝ} (hc : 1 ≤ C)
    (hC : ∀ t ∈ times R, squareCost g 3 t ≤ C) (hD : ZoomBound g R D 3 3)
    (he : 1 ≤ E) (hE : ∀ p ∈ strip R (-R/2), mag g 2 p ≤ E)
    (ha : Capacity g R T' A) (ht : t ≤ T') (hx : x ∈ ball t)
    (hd : 0 < depth (point t x)) (hk : Scale A (depth (point t x)) k)
    (hr : Reach R t (R/2)) :
    mag g 2 (point t x) ≤ secondK Λ B C D E*k := by
  have hh := hk.short ha.large hd (depth_le (point_outer hr.present hx))
  have hs : Reach R t (span k) :=
    ⟨hr.tip,span_pos hk.pos,hr.start.trans (sub_le_sub_left hh _)⟩
  have hn := (pathK_pos Λ B).le
  have hm := zero_le_one.trans (track_big b.pos).1
  have hu := both_kernels hk.pos hh (mul_nonneg (ballK_pos b.pos).le (zero_le_one.trans hc))
    (b.mean_cont hr hx 3) (fun _ hu => b.short_S hD ha ht hx hd hk hs hu)
    (fun _ hu => b.mean_low hr hx hd hc hC hu)
  have hi := right_mem_Icc.mpr hr.radius.le
  have hl := b.mean_le hr hx 2 hi (C := E) (fun _ hy =>
    hE _ ⟨track_mem b.big hr hx hy hi,show t-R/2 ≤ -R/2 by linarith only [hr.tip]⟩)
  have hj := hl.trans (le_mul_of_one_le_right (mul_nonneg disk_pos.le
    (zero_le_one.trans he)) hk.big)
  apply le_of_mul_le_mul_left _ disk_pos
  refine (b.mean_Y hB hr hx).trans ((add_le_add (mul_le_mul_of_nonneg_left hj hn)
    (mul_le_mul_of_nonneg_left hu (mul_nonneg hn hm))).trans_eq ?_)
  have hv := disk_pos
  unfold secondK
  field_simp

theorem second_bound : ∃ C : ℝ, 1 ≤ C ∧ ZoomBound g R C 2 1 := by
  obtain ⟨B,_,hB⟩ := b.offset_bound
  obtain ⟨C,hc,hC⟩ := b.low_square
  obtain ⟨D,_,hD⟩ := b.third_bound
  obtain ⟨E,he,hE⟩ := b.first_bound 2
  refine ⟨max E (secondK Λ B C D E),he.trans (le_max_left _ _),?_⟩
  intro T' A ha p hp hd k hk
  rw [pow_one]
  rcases le_total (p 0) (-R/2) with h|h
  · exact (hE _ ⟨hp.1,h⟩).trans ((le_max_left _ _).trans (le_mul_of_one_le_right
      (zero_le_one.trans (he.trans (le_max_left _ _))) hk.big))
  have hr : Reach R (p 0) (R/2) :=
    ⟨hp.1.2.1,half_pos b.positive,by linarith⟩
  have hl := b.second_late hB hc hC hD he hE ha hp.2 (x := space p)
    (ball_iff.mpr hp.1.2.2) (by rwa [point_self]) (by rwa [point_self]) hr
  rw [point_self] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hk.pos.le)

end Data

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
