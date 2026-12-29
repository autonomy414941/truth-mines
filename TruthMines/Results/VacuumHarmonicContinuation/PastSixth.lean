module

public import TruthMines.Results.VacuumHarmonicContinuation.PastKinetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Terminal sixth power with constants independent of the trace cutoff -/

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
namespace Past

theorem cubic_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3 ≤ 4*(x^3+y^3) := by
  nlinarith only [mul_nonneg (sq_nonneg (x-y)) (add_nonneg hx hy)]

theorem cone_sixth {x h c : ℝ} (hp : 0 < h) (hs : 0 ≤ x) (he : x ≤ c*h) :
    x^6/h^3 ≤ c^3*x^3 := by
  rw [div_le_iff₀ (by positivity)]
  exact le_trans (by ring_nf; exact le_rfl : x^6 ≤ x^3*x^3)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs he 3)
      (show 0 ≤ x^3 by positivity)).trans_eq (by ring))

def sixthK (C : ℝ) := (4*timeK C*C)^6*4 + 64

variable {u : Arc} {a t C h l m s : ℝ}

namespace Control

variable (b : Control u a t C h)
include b

theorem sixth {x E L : ℝ} (hs : 0 ≤ x) (hk : x ≤ u.K t + u.A t)
    (hp : 0 < L) (ht : L ≤ t-a) (he : 4*timeK C/L ≤ E) :
    x^6 / h^3 ≤ sixthK C * (peak a u.f t^3 + peak a u.q t^3) + E^3*x^3 := by
  have hc := b.Cp
  have hh := b.hc
  have hn : 0 < timeK C := by linarith only [timeK_big hc]
  have hE : 0 < E := lt_of_lt_of_le (by positivity) he
  have hy := b.fpos
  have hq := b.qpos
  have hv : 0 ≤ E^3*x^3 := by positivity
  have hlo : 0 ≤ peak a u.f t ^ 3 + peak a u.q t ^ 3 := by positivity
  have h1 : 64 ≤ sixthK C := le_add_of_nonneg_left (by positivity)
  have h2 : (4*timeK C*C)^6*4 ≤ sixthK C := le_add_of_nonneg_right (by norm_num)
  have hr := b.nr t (right_mem_Icc.mpr b.ct)
  have ht' : x^6 / h^3 = (x^2 / h)^3 := by rw [div_pow,← pow_mul]
  rcases le_or_gt x (2*u.A t) with hf|hf
  · have h3 : x^2/h ≤ 4 * peak a u.f t := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (peak_self b.cf (right_mem_Icc.mpr b.ct)) (by norm_num : (0:ℝ) ≤ 4))
      rw [Arc.f,← mul_div_assoc]
      exact div_le_div₀ (by positivity) (by nlinarith only [pow_le_pow_left₀ hs hf 2]) hr b.rt
    rw [ht']
    refine le_trans (pow_le_pow_left₀ (by positivity) h3 3) ?_
    linarith only [hv,mul_le_mul_of_nonneg_right h1 hlo,pow_nonneg hq 3]
  have hl : x ≤ 2*u.K t := by linarith only [hf,hk]
  rcases b.alternative hp ht with hb|hb
  · have ha : x ≤ E*h := by
      rw [div_eq_mul_inv] at hb he
      linarith only [hl,hb,mul_le_mul_of_nonneg_right he hh.le]
    exact (cone_sixth hh hs ha).trans
      (le_add_of_nonneg_left (mul_nonneg (le_trans (by norm_num) h1) hlo))
  have h3 : x^2/h ≤ (4*timeK C*C)^2 * u.z a t := by
    rw [div_le_iff₀ hh]
    linarith only [pow_le_pow_left₀ hs hl 2,hb]
  rw [ht']
  refine (pow_le_pow_left₀ (by positivity) h3 3).trans ?_
  have hz : u.z a t ^ 3 ≤ 4*(peak a u.f t^3 + peak a u.q t^3) := cubic_add hy hq
  rw [mul_pow,← pow_mul,show (2:ℕ)*3=6 from rfl]
  linarith only [hv,mul_le_mul_of_nonneg_right h2 hlo,
    mul_le_mul_of_nonneg_left hz (show 0 ≤ (4*timeK C*C)^6 by positivity)]

end Control

end Past

end TruthMines.Results.VacuumHarmonicContinuation
