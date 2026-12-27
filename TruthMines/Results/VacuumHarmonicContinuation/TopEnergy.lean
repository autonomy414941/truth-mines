module

public import TruthMines.Results.VacuumHarmonicContinuation.HighCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing the dissipation by one fixed multiplier strength -/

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

def strengthK (Λ : ℝ) := highK Λ * (1 + mixedK Λ^2)

theorem strengthK_pos {Λ : ℝ} (hl : 0 < Λ) : 0 < strengthK Λ :=
  mul_pos (highK_pos hl) (by positivity)

theorem high_integral : u.top u.stop ≤ u.top (-u.R) + u.total u.net := by
  have hc := strip_cut u.term u.cNet
  have hh : (∫ t in (-u.R)..u.stop, -(cut t u.net)) ≤ -u.top u.stop - -u.top (-u.R) := by
    refine Past.gain (f := fun s => -u.top s) u.term.1 ?_ hc.neg ?_
    · intro s hs
      obtain ⟨v,hv,_⟩ := u.high_deriv hs
      exact hv.neg.continuousAt.continuousWithinAt
    intro s hs
    obtain ⟨v,hv,he⟩ := u.high_deriv (Ioo_subset_Icc_self hs)
    exact ⟨-v,hv.neg,neg_le_neg he⟩
  rw [intervalIntegral.integral_neg] at hh
  unfold total
  linarith only [hh]

theorem top_cost :
    u.total u.topCost = u.total u.D + (u.total u.P + u.total u.Vcost + u.total u.M) +
      u.total u.E := by
  have h₁ : ContinuousOn (fun p => u.P p + u.Vcost p) u.region := u.cP.add u.cV
  have h₂ : ContinuousOn (fun p => u.P p + u.Vcost p + u.M p) u.region := h₁.add u.cM
  have h₃ : ContinuousOn (fun p => u.D p + (u.P p + u.Vcost p + u.M p)) u.region :=
    u.cD.add h₂
  unfold topCost
  rw [u.total_add h₃ u.cE,u.total_add u.cD h₂,u.total_add h₁ u.cM,u.total_add u.cP u.cV]

theorem top_net :
    u.total u.net = highK u.Λ * u.total u.topCost - u.q * u.total u.D := by
  rw [← u.total_mul,← u.total_mul,← u.total_sub (u.cCost.const_mul _) (u.cD.const_mul _)]
  rfl

theorem top_end {B : ℝ} (hB : Cutoff u.g u.R u.Λ u.σ B) (hq : u.q = strengthK u.Λ) :
    u.top u.stop ≤ u.top (-u.R) +
      highK u.Λ * (2*paidK u.Λ B+1) * u.total u.E := by
  have hm := u.high_integral
  rw [u.top_net,u.top_cost,hq,strengthK] at hm
  linarith only [hm,mul_le_mul_of_nonneg_left (u.absorb hB) (highK_pos u.geom.pos).le]

def endK (R C Λ σ B : ℝ) :=
  highK Λ * (2*paidK Λ B+1) * (R * allowanceK R C Λ σ)

theorem top_bound {B : ℝ} (hB : Cutoff u.g u.R u.Λ u.σ B) (hq : u.q = strengthK u.Λ) :
    u.top u.stop ≤ u.top (-u.R) + endK u.R u.C u.Λ u.σ B * u.A^7 := by
  have hn := highK_pos u.geom.pos
  have hm := paidK_nn u.geom.pos hB.pos
  refine (u.top_end hB hq).trans (add_le_add le_rfl ?_)
  unfold endK
  exact (mul_le_mul_of_nonneg_left u.total_E (by positivity)).trans_eq (by ring)

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
