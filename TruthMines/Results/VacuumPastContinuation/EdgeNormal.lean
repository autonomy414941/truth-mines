module

public import TruthMines.Results.VacuumPastContinuation.NormalColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The new unit normal and time orientation -/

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
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

open TruthMines.Results.VacuumCurvatureContinuation.Radial

namespace Edge

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (E : Edge P S₀ c) {q : V}

theorem adm (hq : q ∈ cone E.R) :
    ‖shift (E.metric q)‖ ≤ E.limit ∧ lapseSq (E.metric q) = -form P c.symm (E.F q) 0 0 := by
  obtain ⟨u,hu,hm⟩ := E.axial q hq
  have ht := E.domain hq
  have h0 : u 0 = 1 := by rw [← E.dt q ht,hu,event_time]
  have he (v : V) : formAt (E.metric q) v u = v 0 * form P c.symm (E.F q) 0 0 := by
    rw [E.pair ht,hu,(E.block ht).axial_pair,E.dt q ht]
  obtain ⟨hs,hc⟩ := normal_vector (E.symm ht) (E.positive hq) he h0
  exact ⟨by rw [hs,norm_neg]; exact hm.trans E.speed_le,hc⟩

theorem clock (hq : q ∈ cone E.R) :
    0 ≤ lapseSq (E.metric q) ∧ E.limit⁻¹ ≤ lapse (E.metric q) ∧ lapse (E.metric q) ≤ E.limit := by
  have hb := E.block (E.domain hq)
  have ht := hb.time
  have h := (E.pinch q hq).clock hb
  have he : E.K ≤ E.limit^2 := by nlinarith [E.metric_le,E.large_limit]
  have hp := E.limit_pos
  rw [lapse,(E.adm hq).2]
  refine ⟨ht.le,?_,Real.sqrt_le_iff.mpr ⟨hp.le,h.2.trans he⟩⟩
  rw [Real.le_sqrt (inv_nonneg.mpr hp.le) ht.le,inv_pow,
    inv_le_iff_one_le_mul₀ (sq_pos_of_pos hp),mul_comm]
  exact h.1.trans (mul_le_mul_of_nonneg_right he ht.le)

theorem normal_future (hq : q ∈ cone E.R) :
    pairing P E.lift q (normal (E.metric q)) < 0 := by
  have ht := E.domain hq
  have hp : 0 < lapse (E.metric q) :=
    (inv_pos.mpr E.limit_pos).trans_le (E.clock hq).2.1
  have hv : quad (E.metric q) (vec (normal (E.metric q))) = -1 :=
    (admObserverCovec4_eq_and_unit E.metric q (E.symm ht) (E.positive hq) hp).2
  exact (E.future ht _ (hv.trans_le (by norm_num))).mpr (inv_pos.mpr hp)

theorem exit (hq : q ∈ cone E.R) (he : ‖space q‖ = -q 0)
    (v : Col) (hc : dotProduct v ((E.metric q).mulVec v) ≤ 0)
    (hf : pairing P E.lift q v < 0) :
    0 ≤ v 0 + ∑ i : Fin 3, (space q i / ‖space q‖)*v i.succ := by
  have ht := E.domain hq
  have h₀ := (E.future ht (vec v) hc).mp hf
  apply (E.wall q hq he (vec v) h₀ _).le
  have hp : 0 < fderiv ℝ E.F q (vec v) 0 := by rw [E.dt q ht]; exact h₀
  have hv := ((E.block ht).test _ hp).mp ((E.squares ht (vec v)).symm.trans_le hc)
  rwa [E.dt q ht] at hv

end Edge

end Geometry

end TruthMines.Results.VacuumPastContinuation
