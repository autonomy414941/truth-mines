module

public import TruthMines.Results.VacuumHarmonicContinuation.VerticalEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining space and time before absorption -/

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

def spatialLead (Λ : ℝ) := 16*energyK Λ^2*trackK Λ

def multiplier (Λ : ℝ) := 1 + 4*leadV Λ*Λ^3*spatialK Λ

def mixedK (Λ : ℝ) := multiplier Λ * spatialLead Λ + 1

def paidK (Λ B : ℝ) := multiplier Λ * midK Λ + 4*leadV Λ*Λ^3*spatialK Λ + B^3

theorem multiplier_nn {Λ : ℝ} (hl : 0 < Λ) : 0 ≤ multiplier Λ := by
  have := leadV_nn hl
  have := spatialK_nn hl
  unfold multiplier
  positivity

theorem paidK_nn {Λ B : ℝ} (hl : 0 < Λ) (hb : 0 < B) : 0 ≤ paidK Λ B := by
  have := leadV_nn hl
  have := spatialK_nn hl
  have := multiplier_nn hl
  have := midK_nn hl
  unfold paidK
  positivity

theorem Q_total : u.total u.Q ≤ spatialK u.Λ * (u.total u.P + u.total u.E) := by
  have he := u.integrable u.cE
  have hp := u.integrable u.cP
  unfold total
  rw [← intervalIntegral.integral_add hp he,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on u.term.1 (u.integrable u.cQ)
    ((hp.add he).const_mul _) (fun _ ht => u.Q_slice ht)

theorem P_total : u.total u.P ≤ spatialLead u.Λ * u.total u.M + midK u.Λ * u.total u.E := by
  have he := (u.integrable u.cE).const_mul (midK u.Λ)
  have hm := (u.integrable u.cM).const_mul (spatialLead u.Λ)
  unfold total
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hm he]
  exact intervalIntegral.integral_mono_on u.term.1 (u.integrable u.cP)
    (hm.add he) (fun _ ht => u.P_slice ht)

theorem combine {B : ℝ} (hB : Cutoff u.g u.R u.Λ u.σ B) :
    u.total u.P + u.total u.Vcost + u.total u.M ≤
      mixedK u.Λ * u.total u.M + paidK u.Λ B * u.total u.E := by
  have hl := u.geom.pos
  have hv := leadV_nn hl
  have h₁ := u.V_total hB
  have h₂ := mul_le_mul_of_nonneg_left u.Q_total (show 0 ≤ 4*leadV u.Λ*u.Λ^3 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left u.P_total (multiplier_nn hl)
  unfold mixedK paidK
  unfold multiplier at h₃ ⊢
  linarith only [h₁,h₂,h₃]

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
