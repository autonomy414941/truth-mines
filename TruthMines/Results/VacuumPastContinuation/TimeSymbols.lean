module

public import TruthMines.Results.VacuumPastContinuation.OriginalConnection
public import TruthMines.Results.VacuumPastContinuation.EdgeJacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact upper-time symbol transport without any second derivative loss -/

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
open TruthMines.Results.VacuumCumulativeContinuation

namespace Edge

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (E : Edge P S₀ c) {q : V}

theorem hessian_zero (hq : q ∈ E.U) (a b : Idx) :
    pderivE4 a (fun y => jacMatrix4 E.F y 0 b) q = 0 := by
  have he : (fun y => jacMatrix4 E.F y 0 b) =ᶠ[𝓝 q] Function.const V (Frame.d b 0) := by
    filter_upwards [E.change.opens.mem_nhds hq] with y hy
    exact (derivative_entry (E.smooth hy) 0 b).trans (E.dt y hy _)
  unfold pderivE4
  rw [he.fderiv_eq,fderiv_const]
  rfl

theorem transport (hq : q ∈ E.U) (a b : Idx) :
    christoffel4 E.metric q 0 a b =
      ∑ j, ∑ k, christoffel4 (form P c.symm) (E.F q) 0 j k *
        jacMatrix4 E.F q j a * jacMatrix4 E.F q k b := by
  have he := transport_symbols c.open_target E.slice.smooth E.slice.einstein.lorentzian
    E.change.opens E.change.smooth (fun _ hy => E.change.nonsingular hy) E.maps hq
    (E.local_metric hq) a b
  have ht := E.dt q hq (coefficients E.metric q a b)
  rw [he,acceleration_component _ (E.change.smooth _ hq),E.hessian_zero hq,zero_add] at ht
  exact ht.symm

def symbolCap := 288 * E.K^3 * E.jacCap^2

theorem symbol_pos : 0 < E.symbolCap := by
  have hk := zero_lt_one.trans_le E.one
  have hj := E.jac_pos
  unfold symbolCap
  positivity

theorem time_range (hq : q ∈ cone E.R) : -q 0 ∈ Ioc (0 : ℝ) 1 :=
  ⟨neg_pos.mpr hq.2.1,(neg_le.mp hq.1).trans E.short.le⟩

theorem expense (hq : q ∈ cone E.R) : 0 < E.A (-q 0) + 1 :=
  add_pos_of_nonneg_of_pos (E.nn _ (E.time_range hq)) zero_lt_one

theorem time_bound (hq : q ∈ cone E.R) (a b : Idx) :
    |christoffel4 E.metric q 0 a b| ≤ E.symbolCap * (E.A (-q 0)+1) := by
  have ht := E.domain hq
  have h := E.slice.original (E.slice.target.mp (E.maps ht)) E.one (E.pinch q hq)
    (E.expense hq).le (E.control q hq)
  rw [E.transport ht]
  refine (sum_abs4 fun j => sum_abs4 fun k =>
    bound_mul (bound_mul (h j k) (E.jac hq j a)) (E.jac hq k b)).trans_eq ?_
  unfold symbolCap
  ring

end Edge

end Geometry

end TruthMines.Results.VacuumPastContinuation
