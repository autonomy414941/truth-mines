module

public import TruthMines.Results.VacuumHarmonicContinuation.PastArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Length dependent control on a vertical segment -/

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

variable {u : Arc} {a t C h l m s : ℝ}

namespace Control

variable (b : Control u a t C h)
include b

theorem mean_A (hl : 0 < l) (hh : l ≤ t-a) :
    C*l * avg u.A t l ≤ value C h (u.z a t) l := by
  have he := back_subset hh
  have hi : avg (fun s => 2*C*l * u.A s) t l ≤
      avg (fun s => u.r s + C^2*l^2 * u.f s) t l := by
    refine avg_mono hl (continuousOn_const.mul (b.cA.mono he))
      ((b.cr.mono he).add (continuousOn_const.mul (b.cf.mono he))) ?_
    intro s hs
    have hr := b.nr s (he hs)
    rw [Arc.f,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hr]
    nlinarith only [sq_nonneg (u.r s - C*l*u.A s)]
  rw [avg_scale,avg_add hl (b.cr.mono he)
    (show ContinuousOn (fun s => C^2*l^2 * u.f s) _ from continuousOn_const.mul
      (b.cf.mono he)),avg_scale] at hi
  have hf := mul_le_mul_of_nonneg_left (b.fle hl hh)
    (mul_nonneg (sq_nonneg C) (sq_nonneg l))
  unfold value
  linarith only [hi,hf,b.mean_trace hl hh]

theorem mean_r (hl : 0 < l) (hh : l ≤ t-a) :
    avg u.r t l ≤ 2 * value C h (u.z a t) l := by
  linarith only [b.mean_trace hl hh,b.mean_A hl hh,b.cost l]

theorem max_Y (hl : 0 < l) (hh : l ≤ t-a) (hm : ∀ x ∈ Icc (t-l) t, u.K x ≤ m)
    (hs : s ∈ Icc (t-l) t) :
    u.Y s ≤ (2*C+1) * value C h (u.z a t) l + C*l*m := by
  have he := back_subset hh
  have hK := b.cK.mono he
  have hA := b.cA.mono he
  have hu : u.Y s - C*l*(avg u.K t l + avg u.A t l) ≤ avg (fun x => C*u.r x) t l := by
    apply avg_min hl (continuousOn_const.mul (b.cr.mono he))
    intro x hx
    have hd := norm_swing (b.cY.mono he) (continuousOn_const.mul (hK.add hA))
      (fun v hv => b.nY _ (he hv))
      (fun v hv => mul_nonneg b.Cp.le (add_nonneg (b.nK _ (he hv)) (b.nA _ (he hv))))
      (fun v hv => b.slow v (Ioo_subset_Ioo (show a ≤ t-l by linarith) le_rfl hv)) hx hs
    simp only [Pi.mul_apply,Pi.add_apply,avg_expand _ _ hl,avg_scale,avg_add hl hK hA] at hd
    simp only [Pi.mul_apply]
    linarith only [hd,b.Yle _ (he hx)]
  rw [avg_scale] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left (avg_max hl hK hm) (mul_pos b.Cp hl).le,
    mul_le_mul_of_nonneg_left (b.mean_r hl hh) b.Cp.le,b.mean_A hl hh]

theorem oscillation (hl : 0 < l) (hh : l ≤ t-a)
    {x : ℝ} (hx : x ∈ Icc (t-l) t) (hs : s ∈ Icc (t-l) t) :
    u.K x - u.K s ≤ C*l*u.z a t := by
  have he := back_subset hh
  have hd := norm_swing (b.cK.mono he) (continuousOn_const.mul (b.cq.mono he))
    (fun v hv => b.nK _ (he hv)) (fun v hv => mul_nonneg b.Cp.le (b.nq _ (he hv)))
    (fun v hv => b.fast v (Ioo_subset_Ioo (show a ≤ t-l by linarith) le_rfl hv)) hs hx
  simp only [Pi.mul_apply,avg_expand _ _ hl,avg_scale] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left (b.qle hl hh) (mul_pos b.Cp hl).le]

end Control

end Past

end TruthMines.Results.VacuumHarmonicContinuation
