module

public import TruthMines.Results.VacuumPastContinuation.Switch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform derivative cost of the transition across a fixed ratio of space to time -/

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

variable (S)

theorem level_bound (ht : 0 < p.1) (hx : p.2 ≠ 0) (hb : 2*S.amplitude*‖p.2‖ ≤ p.1)
    (q : ℝ × Space) :
    |fderiv ℝ S.level p q| * ‖p.2‖ ≤ 4*S.amplitude*(‖q.2‖+|q.1|) := by
  have ha := S.amp_ge
  have hp := S.amp_pos
  have hh : ‖p.2‖ ≤ p.1 := by
    linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg p.2),norm_nonneg p.2]
  have hl : S.level p ≤ 2 := (div_le_iff₀ ht).mpr (by linarith)
  have hn : 0 ≤ S.level p := by unfold level; positivity
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  rw [mul_comm,← abs_of_pos ht,← abs_mul,S.level_rate ht hx]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 4*S.amplitude),abs_mul,
    abs_of_nonneg hn,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (dist0_bound _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

end Stage

/-- Uniform bound for the derivative of the fixed cutoff profile. -/
structure SwitchCost where
  A : ℝ
  one : 1 ≤ A
  bound : ∀ r, |deriv smoothTransition r| ≤ A

theorem exists_switchCost : Nonempty SwitchCost := by
  obtain ⟨a,h1,h2⟩ := transition_bound
  exact ⟨⟨a,h1,h2⟩⟩

variable (C : SwitchCost)

theorem SwitchCost.pos : 0 < C.A := zero_lt_one.trans_le C.one

theorem cutoff_bound (S : Stage O) (ht : 0 < p.1) (hx : p.2 ≠ 0) (q : ℝ × Space) :
    |fderiv ℝ S.cutoff p q| * ‖p.2‖ ≤ C.A*(4*S.amplitude*(‖q.2‖+|q.1|)) := by
  have ha := C.pos
  have hb := S.amp_pos
  rcases lt_or_ge p.1 (2*S.amplitude*‖p.2‖) with hh|hh
  · rw [(S.cutoff_full ht hh).fderiv_eq, (hasFDerivAt_const (1:ℝ) p).fderiv]
    simp only [zero_apply,abs_zero,zero_mul]
    positivity
  rw [S.cutoff_rate ht hx,abs_mul,mul_assoc]
  exact mul_le_mul (C.bound _) (S.level_bound ht hx hh q) (by positivity) ha.le

end Travel

end TruthMines.Results.VacuumPastContinuation
