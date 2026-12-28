module

public import TruthMines.Results.VacuumHarmonicContinuation.UniformScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrable deformation on the inner cone -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s r B T' A k C : ℝ}
  {x y : Vec3} {f : ℝ → ℝ}

theorem inner_outer (hp : p ∈ cone R) : p ∈ outer R :=
  ⟨hp.1,hp.2.1,by linarith only [hp.2.1,hp.2.2]⟩

theorem inner_power {y d a : ℝ} (hy : 0 ≤ y) (ha : 0 < a) (hd : 3/4*a ≤ d)
    (hc : 1 ≤ C) (hA : 0 < A) (he : d^3*y^4 ≤ C*A^4) :
    y ≤ 2*C*A*a^(-3/4:ℝ) := by
  have hp := zero_lt_one.trans_le hc
  apply (pow_le_pow_iff_left₀ hy (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast ha.le,show (-3/4:ℝ)*↑(4:ℕ) = -↑(3:ℕ) by norm_num,
    Real.rpow_neg ha.le,Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hb := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ 3/4*a by positivity) hd 3) (pow_nonneg hy 4)
  have hu := mul_le_mul_of_nonneg_right (le_self_pow₀ hc (show (4:ℕ) ≠ 0 by decide))
    (pow_nonneg hA.le 4)
  linarith only [hb.trans he,hu,mul_pos hp (pow_pos hA 4)]

theorem Bounds.inner_high (h : Bounds g R C) (b : Patch g U R Λ) (ha : Uniform g R A)
    (ht : t ∈ times R) :
    high g t ≤ 8*Λ*C*A*(-t)^(-3/4:ℝ) := by
  refine csSup_le ⟨_,0,Metric.mem_closedBall_self (neg_nonneg.mpr ht.2.le),rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  have hi : point t x ∈ cone R :=
    ⟨ht.1,ht.2,by rw [point_space]; simpa [ballAt] using hx⟩
  have hd : 3/4*(-t) ≤ depth (point t x) := depth_inner hi
  have hp := inner_outer hi
  have hn := neg_pos.mpr ht.2
  have hq := ha.2 t ht
  have hv := h.weighted hq ⟨hp,le_rfl⟩ (lt_of_lt_of_le (by positivity) hd)
  have hu := inner_power hv.low hn hd h.big hq.pos hv.fourth
  exact (deform_bound b.geo (b.mem hp) (b.lapse_pos hp) (b.upper hp)).trans
    (by linarith only [mul_le_mul_of_nonneg_left hu b.pos.le])

theorem rate_integral {H : ℝ → ℝ} (ht : t ∈ times R) (hc : 0 ≤ C)
    (hh : ContinuousOn H (Icc (-R) t))
    (hn : ∀ s ∈ Icc (-R) t, H s ≤ C*(-s)^(-3/4:ℝ)) :
    (∫ s in (-R)..t, H s) ≤ C * (R^(-3/4+1:ℝ)/(-3/4+1)) := by
  have hj : ContinuousOn (fun s : ℝ => (-s)^(-3/4:ℝ)) (Icc (-R) t) :=
    continuousOn_id.neg.rpow_const fun _ hs => Or.inl (neg_pos.mpr (hs.2.trans_lt ht.2)).ne'
  refine (intervalIntegral.integral_mono_on ht.1 (hh.intervalIntegrable_of_Icc ht.1)
    ((hj.const_mul C).intervalIntegrable_of_Icc ht.1) hn).trans ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg
    (fun s : ℝ => s^(-3/4:ℝ)),neg_neg,integral_rpow (Or.inl (by norm_num))]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (neg_nonneg.mpr ht.2.le) _)) (by norm_num)) hc

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
