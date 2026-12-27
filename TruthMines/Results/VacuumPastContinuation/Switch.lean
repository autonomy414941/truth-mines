module

public import TruthMines.Results.VacuumPastContinuation.RatioRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Turning off the angular dependence near the central line -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Travel

variable {O : Optics} {S : Stage O} {G : Guard S} {x y v : Space} {s t r u : ℝ}

open Real

variable {p : ℝ × Space}

namespace Stage

def level (S : Stage O) (p : ℝ × Space) : ℝ := 4*S.amplitude*‖p.2‖/p.1

def cutoff (S : Stage O) (p : ℝ × Space) := smoothTransition (S.level p - 1)

variable (S)

theorem level_smooth (ht : 0 < p.1) (hx : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ S.level p :=
  (contDiffAt_const.mul (contDiffAt_snd.norm ℝ hx)).div contDiffAt_fst ht.ne'

theorem level_cont (ht : 0 < p.1) : ContinuousAt S.level p :=
  (continuousAt_const.mul continuousAt_snd.norm).div continuousAt_fst ht.ne'

theorem level_eq (ht : 0 < p.1) : S.level p * p.1 = 4*S.amplitude*‖p.2‖ :=
  div_mul_cancel₀ _ ht.ne'

theorem level_rate (ht : 0 < p.1) (hx : p.2 ≠ 0) (q : ℝ × Space) :
    p.1 * fderiv ℝ S.level p q =
     4*S.amplitude*fderiv ℝ dist0 p.2 q.2 - S.level p * q.1 := by
  have hd := ((S.level_smooth ht hx).differentiableAt (by simp)).hasFDerivAt
  have he : S.level * Prod.fst =ᶠ[𝓝 p] fun z => 4*S.amplitude * dist0 z.2 := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht)] with z hz using S.level_eq hz
  have hr := ((dist0_diff hx).hasFDerivAt.comp (f := Prod.snd) p hasFDerivAt_snd).const_mul
    (4*S.amplitude)
  have h := congrArg (fun L : (ℝ × Space) →L[ℝ] ℝ => L q)
    ((hd.mul hasFDerivAt_fst).fderiv.symm.trans (he.fderiv_eq.trans hr.fderiv))
  change S.level p * q.1 + p.1 * fderiv ℝ S.level p q =
    4*S.amplitude * fderiv ℝ dist0 p.2 q.2 at h
  exact eq_sub_of_add_eq' h

theorem cutoff_smooth (ht : 0 < p.1) (hx : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ S.cutoff p :=
  (smoothTransition.contDiff (n := (⊤:ℕ∞))).contDiffAt.comp
    (f := fun z => S.level z - 1) p ((S.level_smooth ht hx).sub contDiffAt_const)

theorem cutoff_rate (ht : 0 < p.1) (hx : p.2 ≠ 0) (q : ℝ × Space) :
    fderiv ℝ S.cutoff p q =
      deriv smoothTransition (S.level p-1) * fderiv ℝ S.level p q := by
  have hl := ((S.level_smooth ht hx).differentiableAt (by simp)).hasFDerivAt
  have hd := (smoothTransition.contDiff (n := (⊤:ℕ∞))).differentiable (by simp)
  have hh := (hd (S.level p-1)).hasDerivAt.comp_hasFDerivAt
    (f := fun z => S.level z-1) p (hl.sub_const 1)
  exact congrArg (fun L : (ℝ × Space) →L[ℝ] ℝ => L q) hh.fderiv

theorem cutoff_radial (ht : 0 < p.1) (hx : p.2 ≠ 0) :
    0 ≤ fderiv ℝ S.cutoff p (0,p.2) := by
  rw [S.cutoff_rate ht hx]
  apply mul_nonneg smoothTransition.monotone.deriv_nonneg
  apply nonneg_of_mul_nonneg_right _ ht
  rw [S.level_rate ht hx]
  simp only [dist0_radial hx,mul_zero,sub_zero]
  have := S.amp_pos
  positivity

theorem cutoff_full (ht : 0 < p.1) (hh : p.1 < 2*S.amplitude*‖p.2‖) :
    S.cutoff =ᶠ[𝓝 p] fun _ => 1 := by
  have hl : 2 < S.level p := (lt_div_iff₀ ht).mpr (by linarith)
  filter_upwards [(S.level_cont ht).eventually (lt_mem_nhds hl)] with z hz
  exact smoothTransition.one_of_one_le (by change 2 < S.level z at hz; linarith)

theorem cutoff_empty (ht : 0 < p.1) (hx : p.2 = 0) :
    S.cutoff =ᶠ[𝓝 p] fun _ => 0 := by
  have hl : S.level p < 1 := by simp [level,hx]
  filter_upwards [(S.level_cont ht).eventually (gt_mem_nhds hl)] with z hz
  exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hz))

end Stage

end Travel

end TruthMines.Results.VacuumPastContinuation
