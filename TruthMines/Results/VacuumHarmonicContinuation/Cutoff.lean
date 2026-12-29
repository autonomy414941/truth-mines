module

public import TruthMines.Results.VacuumHarmonicContinuation.TrialKinetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Handling the initial time cutoff without changing the leading constant -/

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

structure Cutoff (g : Sym2Field4) (R Λ σ B : ℝ) : Prop where
  pos : 0 < B
  late : 4*Past.timeK (trackK Λ+4)/(R/2) ≤ B
  early : ∀ p ∈ strip R (-R/2), 2*R*σ*mag g 3 p ≤ B

theorem Patch.cutoff (b : Patch g U R Λ) (σ : ℝ) (hs : 0 < σ) :
    ∃ B, Cutoff g R Λ σ B := by
  obtain ⟨C,hc,hC⟩ := b.first_bound 3
  have hr := b.positive
  have hn := zero_lt_one.trans_le hc
  exact ⟨max (2*R*σ*C) (4*Past.timeK (trackK Λ+4)/(R/2)),
    lt_of_lt_of_le (by positivity) (le_max_left _ _),le_max_right _ _,
    fun p hp => (mul_le_mul_of_nonneg_left (hC p hp) (by positivity)).trans (le_max_left _ _)⟩

namespace Trial
variable (u : Trial) {B : ℝ}

theorem early (hB : Cutoff u.g u.R u.Λ u.σ B)
    (hp : p ∈ u.region) (hd : 0 < depth p) (ht : p 0 ≤ -u.R/2) :
    u.S p ≤ B * u.h p := by
  have hn : 0 < u.σ := u.plan.pos
  have hl : u.Y p / 4 + u.σ⁻¹ / depth p / 2 ≤ u.h p := u.plan.hist_lower hp hd
  have he : u.σ⁻¹ / depth p / 2 ≤ u.h p :=
    (le_add_of_nonneg_left (div_nonneg (mag_nn _ _ _) (by norm_num))).trans hl
  have hx : 1 ≤ u.h p * (2 * u.R * u.σ) := by
    rw [div_le_iff₀ (by norm_num),div_le_iff₀ hd,inv_le_iff_one_le_mul₀ hn] at he
    linarith only [he,mul_le_mul_of_nonneg_left (depth_le hp.1)
      (mul_pos (u.h_pos hp hd) hn).le]
  have hr := u.geom.positive
  apply le_of_mul_le_mul_right _ (show 0 < 2*u.R*u.σ by positivity)
  have hb : 2*u.R*u.σ*u.S p ≤ B := hB.early p ⟨hp.1,ht⟩
  linarith only [hb,mul_le_mul_of_nonneg_left hx hB.pos.le]

theorem kinetic (hB : Cutoff u.g u.R u.Λ u.σ B)
    (ht : t ∈ u.timespan) (hx : x ∈ ball t) (hd : 0 < depth (point t x)) :
    u.timeCost (point t x) ≤ Past.sixthK (trackK u.Λ+4) * u.peakSum x t +
      B^3*u.S (point t x)^3 := by
  rcases le_total (-u.R/2) t with hh|hh
  · exact u.kinetic_late ht hx hd hh hB.late
  rw [u.time_eq hd]
  exact (Past.cone_sixth (u.h_pos (u.member ht hx) hd) (mag_nn u.g 3 (point t x))
    (u.early hB (u.member ht hx) hd hh)).trans
    (le_add_of_nonneg_left (mul_nonneg (kin_pos u.Λ) (u.peak_nonneg ht hx hd)))

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
