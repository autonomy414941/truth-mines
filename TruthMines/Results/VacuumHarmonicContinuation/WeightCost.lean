module

public import TruthMines.Results.VacuumHarmonicContinuation.FrozenRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Spatial cost of the main weight and of the reciprocal -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s T' A C σ : ℝ}
  {x : Vec3} {f j : ℝ → ℝ} {v : Direction}

def price (Λ σ y d : ℝ) := y + (2*Λ*d⁻¹ + 128*Λ*y) +
  (σ*gapK Λ*Λ*y + 6*Λ*d⁻¹)

def priceK (C Λ σ : ℝ) := (1+128*Λ+σ*gapK Λ*Λ)*C + 8*Λ

theorem priceK_pos (hc : 0 < C) (hl : 0 < Λ) (hs : 0 < σ) : 0 < priceK C Λ σ := by
  unfold priceK gapK
  positivity

theorem Profile.price_le {d y : ℝ} (h : Profile C A d y s) (hl : 0 < Λ) (hs : 0 < σ) :
    d*price Λ σ y d ≤ priceK C Λ σ*A := by
  have hd := h.depth
  have he : d * price Λ σ y d = (1+128*Λ+σ*gapK Λ*Λ)*(d*y)+8*Λ := by
    unfold price
    field_simp
    ring
  rw [he,priceK]
  have hn : 0 ≤ 1+128*Λ+σ*gapK Λ*Λ := by unfold gapK; positivity
  linarith only [mul_le_mul_of_nonneg_left h.second hn,mul_le_mul_of_nonneg_left h.unit hl.le]

namespace Schedule
variable (a : Schedule g R Λ T' σ j) (b : Patch g U R Λ) (hp : p ∈ strip R T')
include a b hp

theorem cover_gradient (hd : 0 < depth p) (i : J) :
    |derivAlong g p i.succ (cover g R Λ σ j)| ≤
      (σ*gapK Λ*Λ*mag g 2 p + 6*Λ*(depth p)⁻¹)*cover g R Λ σ j p := by
  have hs := a.pos
  have hl := b.pos
  have hg := zero_le_one.trans (le_trans (by norm_num) b.gap_big)
  have hw := shield_pos g R Λ σ j p
  have he : |derivAlong g p i.succ (shield g R Λ σ j)| ≤
      shield g R Λ σ j p * (σ*gapK Λ*(Λ*mag g 2 p)) := by
    unfold shield
    rw [(b.tilt_rate hp.1 a.pay_cont _ i.succ).rate,frame_time,
      ite_eq_right (Fin.succ_ne_zero _),zero_mul,add_zero,abs_mul,
      abs_of_pos (tilt_pos _ _ _ _ _),abs_mul,abs_neg,abs_of_nonneg (mul_nonneg hs.le hg)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b.log_axis hp.1 i.succ)
      (mul_nonneg hs.le hg)) hw.le
  unfold cover
  rw [cover_axis hp.1.2.1 (a.shield_reg b hp.1)]
  refine (bound_add (bound_mul he (held (by positivity)))
    (bound_mul (held hw.le) (bound_mul (held (by positivity))
      (b.depth_space hp.1 i)))).trans_eq ?_
  field_simp

theorem weights (hd : 0 < depth p) :
    Weights g p (cover g R Λ σ j) (frozen g σ j (p 0)) (price Λ σ (mag g 2 p) (depth p)) := by
  have hl := b.pos
  have hs := a.pos
  have hy := mag_nn g 2 p
  have hf : 0 ≤ 2*Λ*(depth p)⁻¹ + 128*Λ*mag g 2 p := by positivity
  have hw : 0 ≤ σ*gapK Λ*Λ*mag g 2 p + 6*Λ*(depth p)⁻¹ := by unfold gapK; positivity
  refine ⟨cover_nn _ _ _ _ _ _,a.recip_nn hp,?_,(a.small hp hd).trans (by norm_num),
    a.cover_reg b hp.1,a.frozen_reg b hp,?_,?_⟩
  · exact (le_add_of_nonneg_right hf).trans (le_add_of_nonneg_right hw)
  · intro i
    exact (a.cover_gradient b hp hd i).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg hy hf)) (cover_nn _ _ _ _ _ _))
  intro i
  exact (a.recip_error b hp hd i).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left hy).trans (le_add_of_nonneg_right hw)) (a.recip_nn hp))

end Schedule

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
