module

public import TruthMines.Results.VacuumHarmonicContinuation.HistoryBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the high order weight with less than one power of loss -/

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

theorem Data.shield_floor (b : Data g U R Λ f) (hc : 0 < C) (hs : 0 < σ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A : ℝ, 1 ≤ A → ∀ p ∈ outer R,
      κ ≤ Real.sqrt A * (sliceDensity g p *
        shield g R Λ σ (Past.clip f (capFactor C Λ σ*A^4)) p) := by
  have ht := b.pos
  have ha : 0 < σ*gapK Λ := mul_pos hs (lt_of_lt_of_le (by norm_num) b.gap_big)
  obtain ⟨B,hB⟩ := payment_budget b.loss (capFactor_pos hc Λ hs).le ha
  refine ⟨(Λ^2)⁻¹*Real.exp (-(σ*gapK Λ*Λ+B)),by positivity,?_⟩
  intro A hA p hp
  have hn := zero_lt_one.trans_le hA
  let j := Past.clip f (capFactor C Λ σ*A^4)
  have hw := shield_pos g R Λ σ j p
  have he : Real.exp (-(σ*gapK Λ*Λ+B)) ≤ Real.sqrt A * shield g R Λ σ j p := by
    apply (Real.log_le_log_iff (Real.exp_pos _) (mul_pos (Real.sqrt_pos.mpr hn) hw)).mp
    rw [Real.log_exp,Real.log_mul (Real.sqrt_pos.mpr hn).ne' hw.ne',Real.log_sqrt hn.le]
    unfold shield tilt offset j
    rw [Real.log_exp]
    linarith only [hB A hA _ (outer_time hp),mul_le_mul_of_nonneg_left (b.log_bound hp).2 ha.le]
  exact (mul_le_mul (b.space_vol hp).1 he (Real.exp_pos _).le
    (le_trans (by positivity) (b.space_vol hp).1)).trans_eq (mul_left_comm _ _ _)

def initial (g : Sym2Field4) (R Λ σ : ℝ) :=
  waveEnergy g 4 (fun p => Real.exp (-(σ*gapK Λ)*logN g p) * depth p^6) (-R)

namespace Trial
variable (u : Trial)

theorem top_at_start : u.top (-u.R) = initial u.g u.R u.Λ u.σ := by
  refine cut_eq fun x _ => ?_
  have he : point (-u.R) x 0 = -u.R := rfl
  simp only [waveDensity,W,cover,shield,tilt,offset,he,Past.primitive_start,add_zero]

theorem strip_end {κ : ℝ} (he : ∀ p ∈ outer u.R, κ ≤ Real.sqrt u.A *
    (sliceDensity u.g p * shield u.g u.R u.Λ u.σ u.j p)) :
    κ * spent u.g 5 6 u.stop ≤ Real.sqrt u.A * u.top u.stop := by
  have hb := u.geom
  have ht := u.term
  have hw := strip_ball u.term u.cW (right_mem_Icc.mpr ht.1)
  have h₁ := ((depth_ball ht).pow 6).mul ((hb.on_ball ht (mag_cont hb.geo 5)).pow 2)
  have h₂ := onBall.wave_density hb ht hw 4
  rw [spent,top,waveEnergy,← cut_mul,← cut_mul]
  apply cut_mono (h₁.cmul _) (h₂.cmul _)
  intro x hx
  have hh := he _ (point_outer ht hx)
  unfold waveDensity W cover
  exact (mul_le_mul_of_nonneg_right hh (show 0 ≤ depth (point u.stop x)^6 *
    mag u.g 5 (point u.stop x)^2 by positivity)).trans_eq (by ring)

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
