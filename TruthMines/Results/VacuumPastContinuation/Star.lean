module

public import TruthMines.Results.VacuumPastContinuation.Shrink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Star shapedness about a whole ball at every positive cutoff -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

namespace Travel

variable {O : Optics} (S : Stage O) {a b t s : ℝ} {v : ℝ → Space} {x y e : Space}

theorem iterate_segment {P : Space → Prop} {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (step : ∀ u : Space, P u → ∀ d ∈ Icc (0 : ℝ) ε, P ((1-d) • u + d • y))
    (hx : P x) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : P (r • x + (1-r) • y) := by
  have hf := sub_pos.mpr hε.2
  have hl := sub_lt_self (1 : ℝ) hε.1
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one hf.le hl).eventually
    (gt_mem_nhds hr.1) |>.exists
  change (1-ε)^n < r at hn
  induction n generalizing x r with
  | zero => simp only [pow_zero] at hn; exact False.elim (hr.2.not_gt hn)
  | succ n ih =>
    rcases le_total (1-ε) r with h|h
    · simpa only [sub_sub_cancel] using step x hx (1-r) ⟨sub_nonneg.mpr hr.2,by linarith⟩
    have h1 := step x hx ε ⟨hε.1.le,le_rfl⟩
    have hr' : r/(1-ε) ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hr.1 hf,div_le_one_of_le₀ h hf.le⟩
    rw [pow_succ] at hn
    have h2 := ih h1 hr' ((lt_div_iff₀ hf).mpr hn)
    rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hf.ne',add_assoc,← add_smul] at h2
    have eq : r/(1-ε)*ε + (1-r/(1-ε)) = 1-r := by field_simp; ring
    rwa [eq] at h2

theorem Hits.star (h : Hits O a t x) (ha : 0 < a) (hat : a < t) (ht : t ≤ S.T)
    (hy : 4*S.K*‖y‖ ≤ t-a) {d : ℝ} (hd : d ∈ Ico (0 : ℝ) 1) :
    Hits O a t ((1-d) • x + d • y) := by
  obtain ⟨ε,hε,step⟩ := S.step ha hat.le ht
  have hp := sub_pos.mpr hat
  have hz : 4*S.K*‖(t-a)⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← mul_assoc,mul_right_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ hp).mpr (by simpa)
  have hh (x : Space) (h' : Hits O a t x) (u) (hu : u ∈ Icc 0 ε) :
      Hits O a t ((1-u) • x + u • y) := by
    simpa only [smul_inv_smul₀ hp.ne'] using step x h' _ hz _ hu
  simpa only [sub_sub_cancel] using iterate_segment hε hh h
    (show 1-d ∈ Ioc (0 : ℝ) 1 from ⟨sub_pos.mpr hd.2,sub_le_self _ hd.1⟩)

end Travel

end TruthMines.Results.VacuumPastContinuation
