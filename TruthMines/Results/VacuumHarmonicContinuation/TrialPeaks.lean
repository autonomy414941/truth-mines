module

public import TruthMines.Results.VacuumHarmonicContinuation.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The past maximal inequality with a decreasing weight on each label -/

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

namespace Trial

variable (u : Trial) {p : V} {t s : ℝ} {x : Vec3}

def changeW (p : V) := slope (unitCoord 0) u.W p

theorem change_cont : ContinuousOn u.changeW u.region := by
  have he : u.changeW = pderivE4 0 u.W := by
    funext x
    simp [changeW,slope,unitCoord]
  rw [he]
  exact fun _ hp => (((u.plan.cover_reg u.geom hp.1).continuousAt_fderiv one_ne_zero).clm_apply
    continuousAt_const).continuousWithinAt

theorem change_sign (hp : p ∈ u.region) : u.changeW p ≤ 0 := by
  rcases (depth_nonneg hp.1).eq_or_lt with hh|hh
  · unfold changeW W cover σ
    rw [cover_rule u.geom hp.1 (u.plan.shield_reg u.geom hp.1),← hh]
    simp
  have he := u.plan.cover_slope u.geom hp hh (u.geom.vertical hp.1)
  exact he.trans (neg_nonpos.mpr (mul_nonneg
    (mul_nonneg (mul_nonneg u.plan.pos.le (u.h_pos hp hh).le) (u.W_nn _))
    (u.geom.vertical hp.1).1))

theorem F_nn (hp : p ∈ u.region) : 0 ≤ u.F p :=
  mul_nonneg (u.plan.recip_nn hp) (sq_nonneg _)

theorem G_nn (p : V) : 0 ≤ u.G p := sourceJ_nn _ _

theorem cubed {f : V → ℝ} (hf : ContinuousOn f u.region) (hn : ∀ p ∈ u.region, 0 ≤ f p)
    (ht : t ∈ u.timespan) (hx : x ∈ ball t) :
    (∫ s in (-u.R)..t, line x u.W s * Past.peak (-u.R) (line x f) s^3) ≤
      4 * ∫ s in (-u.R)..t, line x u.W s * line x f s^3 := by
  refine Past.weighted_cube ht.1 (u.vert_cont hf ht hx)
    (fun _ hs => hn _ (u.prior ht hx hs)) (u.vert_cont u.cW ht hx)
    (u.vert_cont u.change_cont ht hx) (u.W_nn _) (fun _ hs => u.change_sign (u.prior ht hx hs)) ?_
  intro s hs
  exact along_vertical ((u.plan.cover_reg u.geom (u.prior ht hx
    (Ioo_subset_Icc_self hs)).1).differentiableAt one_ne_zero)

theorem peak_cont (ht : t ∈ u.timespan) (hx : x ∈ ball t) :
    ContinuousOn (u.peakSum x) (Icc (-u.R) t) :=
  ((Past.peak_cont (u.vert_cont u.cF ht hx)).pow 3).add
    ((Past.peak_cont (u.vert_cont u.cG ht hx)).pow 3)

def duo (p : V) := u.W p * (u.F p^3 + u.G p^3)

theorem cDuo : ContinuousOn u.duo u.region :=
  u.cW.mul ((u.cF.pow 3).add (u.cG.pow 3))

theorem duo_le (hp : p ∈ u.region) : u.duo p ≤ u.Λ^3*u.Q p := by
  have hl := u.geom.pos
  have he := (inv_le_iff_one_le_mul₀ (by positivity)).mp (u.comparison hp).1
  have hu : 0 ≤ u.duo p :=
    mul_nonneg (u.W_nn _) (add_nonneg (pow_nonneg (u.F_nn hp) _) (pow_nonneg (u.G_nn _) _))
  change u.duo p ≤ u.Λ^3*(density u.g p * u.duo p)
  linarith only [mul_le_mul_of_nonneg_right he hu]

theorem peaks (ht : t ∈ u.timespan) (hx : x ∈ ball t) :
    (∫ s in (-u.R)..t, line x u.W s * u.peakSum x s) ≤
      4 * ∫ s in (-u.R)..t, line x u.duo s := by
  have h₁ := u.cubed u.cF (fun _ hp => u.F_nn hp) ht hx
  have h₂ := u.cubed u.cG (fun _ _ => u.G_nn _) ht hx
  have hw := u.vert_cont u.cW ht hx
  have hf := u.vert_cont u.cF ht hx
  have hg := u.vert_cont u.cG ht hx
  have hi (f : ℝ → ℝ) (hc : ContinuousOn f (Icc (-u.R) t)) :
      IntervalIntegrable (fun s => line x u.W s * f s^3) volume (-u.R) t :=
    (hw.mul (hc.pow 3)).intervalIntegrable_of_Icc ht.1
  unfold peakSum
  change _ ≤ 4 * ∫ s in (-u.R)..t, line x u.W s * (line x u.F s^3+line x u.G s^3)
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (hi _ (Past.peak_cont hf)) (hi _ (Past.peak_cont hg)),
    intervalIntegral.integral_add (hi _ hf) (hi _ hg),mul_add]
  exact add_le_add h₁ h₂

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
