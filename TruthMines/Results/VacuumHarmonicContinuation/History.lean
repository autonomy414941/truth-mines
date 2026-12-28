module

public import TruthMines.Results.VacuumHarmonicContinuation.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The running supremum of past averages of the capped loss -/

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

def history (R : ℝ) (j : ℝ → ℝ) := Past.peak (-R) j

def payment (R : ℝ) (j : ℝ → ℝ) (t : ℝ) := 2*history R j t

def shield (g : Sym2Field4) (R Λ σ : ℝ) (j : ℝ → ℝ) :=
  tilt g R (payment R j) (σ*gapK Λ)

def cover (g : Sym2Field4) (R Λ σ : ℝ) (j : ℝ → ℝ) (p : V) :=
  shield g R Λ σ j p * depth p^6

theorem history_cont (hf : ContinuousOn j (times R)) : ContinuousOn (history R j) (times R) := by
  intro t ht
  obtain ⟨s,hs,hu⟩ := exists_between ht.2
  have hc := Past.peak_cont (hf.mono (Past.start_sub (t := s) ⟨ht.1.trans hs.le,hu⟩))
  apply (hc t ⟨ht.1,hs.le⟩).mono_of_mem_nhdsWithin
  exact Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs))) (fun _ h => ⟨h.1.1,h.2.le⟩)

theorem strip_subset (R T' : ℝ) : strip R T' ⊆ outer R := fun _ h => h.1

theorem outer_time (hp : p ∈ outer R) : p 0 ∈ times R := ⟨hp.1,hp.2.1⟩

theorem shield_pos (g : Sym2Field4) (R Λ σ : ℝ) (j : ℝ → ℝ) (p : V) :
    0 < shield g R Λ σ j p := tilt_pos _ _ _ _ _

theorem cover_nn (g : Sym2Field4) (R Λ σ : ℝ) (j : ℝ → ℝ) (p : V) :
    0 ≤ cover g R Λ σ j p :=
  mul_nonneg (shield_pos _ _ _ _ _ _).le (by positivity)

namespace Schedule
variable (a : Schedule g R Λ T' σ j)
include a

theorem self_le (ht : t ∈ times R) : j t ≤ history R j t :=
  Past.peak_self (a.cont.mono (Past.start_sub ht)) (right_mem_Icc.mpr ht.1)

theorem hist_nn (ht : t ∈ times R) : 0 ≤ history R j t := (a.nn t ht).trans (a.self_le ht)

theorem pay_cont : ContinuousOn (payment R j) (times R) :=
  continuousOn_const.mul (history_cont a.cont)

theorem pay_nn (t : ℝ) (ht : t ∈ times R) : 0 ≤ payment R j t :=
  mul_nonneg (by norm_num) (a.hist_nn ht)

theorem hist_lower (hp : p ∈ strip R T') (hd : 0 < depth p) :
    mag g 2 p / 4 + σ⁻¹ / depth p / 2 ≤ level g σ (history R j) p :=
  (a.lower p hp hd).trans (add_le_add_left
    (add_le_add_right (a.self_le (outer_time hp.1)) _) _)

theorem shield_upper (b : Patch g U R Λ) (hp : p ∈ outer R) :
    shield g R Λ σ j p ≤ Real.exp (σ*gapK Λ*Λ) :=
  b.exp_upper hp a.pay_nn (mul_nonneg a.pos.le (le_trans (by norm_num) b.gap_big))

theorem shield_reg (b : Patch g U R Λ) (hp : p ∈ outer R) :
    ContDiffAt ℝ 1 (shield g R Λ σ j) p := b.tilt_cont hp a.pay_cont _

theorem cover_reg (b : Patch g U R Λ) (hp : p ∈ outer R) :
    ContDiffAt ℝ 1 (cover g R Λ σ j) p :=
  (a.shield_reg b hp).mul ((depth_rate g hp.2.1 0).regular.pow 6)

theorem cover_cont (b : Patch g U R Λ) :
    ContinuousOn (cover g R Λ σ j) (outer R) :=
  fun _ hp => (a.cover_reg b hp).continuousAt.continuousWithinAt

end Schedule

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
