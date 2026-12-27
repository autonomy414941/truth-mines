module

public import TruthMines.Results.VacuumCurvatureContinuation.Regularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Where the original time axis lies in the new cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

namespace Setup

variable {g : Tensor} {E : Tetrad} {R Λ M r d T : ℝ} {q : V} (c : Setup g E R Λ M r)

variable {t S : ℝ}

include c in
theorem tail_forward (ht : t ∈ Time.span R) : forward (remaining g E 0 t) := by
  have hi := tangent_int c.ctrl ht.1 ht.2.le le_rfl
  have he : IntervalIntegrable (fun s => timeProj (tangent g E s)) volume t 0 :=
    ⟨timeProj.integrable_comp hi.1,timeProj.integrable_comp hi.2⟩
  change ‖spatialMap (∫ s in t..0, tangent g E s)‖ ≤ timeProj (∫ s in t..0, tangent g E s)
  rw [← spatialMap.intervalIntegral_comp_comm hi,← timeProj.intervalIntegral_comp_comm hi]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.2.le ?_ he
  filter_upwards with s hs
  change forward (tangent g E s)
  rw [tangent]
  split_ifs with hh
  · exact (c.facing.vertical c.ctrl.data (center_mem ⟨ht.1.trans hs.1.le,hh⟩) (by simp [center_eq])).1
  have hh : timeUnit = event 1 0 := by rw [event_sum,map_zero,one_smul,add_zero]
  simp [hh,forward]

include c in
theorem clock_limit : Tendsto (clock g E) (𝓝[<] 0) (𝓝 0) := by
  have hc := clock_closed c.ctrl c.size.pos c.size.lt.le 0
    (right_mem_Icc.mpr (neg_neg_of_pos c.size.pos).le)
  unfold ContinuousWithinAt at hc
  rw [show clock g E 0 = 0 by simp [clock,remaining]] at hc
  exact hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsLT (neg_neg_of_pos c.size.pos)) Ioo_subset_Icc_self)))

def home (g : Tensor) (E : Tetrad) (d t : ℝ) :=
  event (clock g E t) (d⁻¹ • (-space (remaining g E 0 t)))

include c in
theorem home_cone (hd : dilation r d) (ht : t ∈ Time.span R) (hs : -S ≤ clock g E t) :
    home g E d t ∈ cone S := by
  have he : 1 ≤ |d| := le_trans (by linarith [c.size.pos]) (show |d| = 1+r/4 from hd).symm.le
  refine ⟨hs,clock_negative c.ctrl c.facing ht,?_⟩
  rw [home,event_time,space_event,norm_smul,Real.norm_eq_abs,abs_inv,norm_neg,clock,neg_neg]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ he)).trans (c.tail_forward ht)

theorem home_seed (hd : dilation r d) (ht : t ∈ Ioo (-R) 0) :
    c.seed d (home g E d t) = center t := by
  have he : c.back (clock g E t) = t := (clock_change c.ctrl c.facing).homeo.left_inv ht
  have hn : d ≠ 0 := abs_pos.mp (lt_of_lt_of_eq (by linarith [c.size.pos]) (show |d| = 1+r/4 from hd).symm)
  rw [seed,home,event_time,space_event,he,smul_inv_smul₀ hn,add_neg_cancel,center_eq]

theorem home_eq (hd : dilation r d) (ht : t ∈ Ioo (-R) 0)
    (hq : home g E d t ∈ wedge (extent g E r) r) :
    c.patch d (home g E d t) = center t := by
  obtain ⟨f,hf⟩ := (c.seeds hd hq).2.2
  have hg := hf.ok
  rw [c.home_seed hd ht] at hg
  have hi : (initial (center t),shot (center t)) ∈ f.D := by
    rw [← f.start]
    exact hg 0 (left_mem_Icc.mpr zero_le_one)
  have hs : shot (center t) = 0 := by simp [center_eq,shot_eq]
  rw [patch,Function.comp_apply,c.home_seed hd ht,Family.radial_eq hg,Family.stationary hi hs]
  change orig (center t) = center t
  simp [orig_event,center_eq]

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
