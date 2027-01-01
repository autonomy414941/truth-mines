/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TerminalSignedGas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Differentiation of the finite, signed terminal partition

The integration parameters are the base weight, the actual
residual action, and the finitely many monomer-subtracted
activities. Bounded measurable parameters are sufficient; no
continuity of the bad-region indicator is required. The
partition derivative is proved by the native finite insertion
identity and dominated differentiation on compact parameter
balls. -/

@[expose] public noncomputable section
open Set Filter Finset MeasureTheory
open scoped Topology
open TruthMines.Core.Probability.StatMech
namespace TruthMines.Results.YangMills4DMassGap.TerminalSignedGas

variable {A Ω:Type*} [DecidableEq A] [Fintype A] [MeasurableSpace Ω]

abbrev InterpolationParams (A:Type*) := ℂ × ℂ × (A→ℂ)

def interpWeight (G:SimpleGraph A)(Λ:Finset A)(t:ℂ)(u:InterpolationParams A):ℂ:=
  u.1*Complex.exp (-t*u.2.1)*scaledGas G Λ u.2.2 t

def interpRate (G:SimpleGraph A)(Λ:Finset A)(t:ℂ)(u:InterpolationParams A):ℂ:=
  u.1*Complex.exp (-t*u.2.1)*
    (-u.2.1*scaledGas G Λ u.2.2 t+
        ∑ p∈Λ,u.2.2 p*scaledGas G (afterInsertion G Λ p) u.2.2 t)

omit [DecidableEq A] [Fintype A] in
theorem interpWeight_hasDerivAt (G:SimpleGraph A)(Λ:Finset A)(u:InterpolationParams A)(t:ℂ):
    HasDerivAt (fun t=>interpWeight G Λ t u) (interpRate G Λ t u) t:=by
  have hlin:HasDerivAt (fun y:ℂ=>-y*u.2.1) (-u.2.1) t:=by
    simpa [id,neg_one_mul] using ((hasDerivAt_id t).neg.mul_const u.2.1)
  have hE:HasDerivAt (fun t:ℂ=>Complex.exp (-t*u.2.1))
      (Complex.exp (-t*u.2.1)*(-u.2.1)) t:=
    (Complex.hasDerivAt_exp _).comp t hlin
  have H:=(hE.const_mul u.1).mul (scaledGas_hasDerivAt G Λ u.2.2 t)
  convert H using 1
  · rfl
  · unfold interpRate
    ring

omit [DecidableEq A] [Fintype A] in
theorem interpWeight_joint_continuous (G:SimpleGraph A)(Λ:Finset A):
    Continuous (fun p:ℂ×InterpolationParams A=>interpWeight G Λ p.1 p.2):=by
  unfold interpWeight scaledGas polymerPartition
  fun_prop

omit [DecidableEq A] [Fintype A] in
theorem interpRate_joint_continuous (G:SimpleGraph A)(Λ:Finset A):
    Continuous (fun p:ℂ×InterpolationParams A=>interpRate G Λ p.1 p.2):=by
  unfold interpRate scaledGas polymerPartition
  fun_prop

def terminalPartition (μ:Measure Ω)(G:SimpleGraph A)(Λ:Finset A)(u:Ω→InterpolationParams A)(t:ℂ):ℂ:=
  ∫ x,interpWeight G Λ t (u x) ∂μ

def terminalPartitionRate (μ:Measure Ω)(G:SimpleGraph A)(Λ:Finset A)(u:Ω→InterpolationParams A)(t:ℂ):ℂ:=
  ∫ x,interpRate G Λ t (u x) ∂μ

omit [DecidableEq A] in
private theorem interp_loc_bound (G:SimpleGraph A)(Λ:Finset A)(t:ℂ)(M:ℝ):
    ∃ C:ℝ,0≤C ∧ ∀ s∈Metric.closedBall t 1,∀ u∈Metric.closedBall (0:InterpolationParams A) M,
      ‖interpWeight G Λ s u‖≤C ∧ ‖interpRate G Λ s u‖≤C:=by
  let K:=Metric.closedBall t 1×ˢ Metric.closedBall (0:InterpolationParams A) M
  have hK:IsCompact K:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩:=(hK.image (interpWeight_joint_continuous G Λ)).isBounded.exists_norm_le
  obtain ⟨D,hD⟩:=(hK.image (interpRate_joint_continuous G Λ)).isBounded.exists_norm_le
  refine ⟨max 0 (max B D),le_max_left _ _,fun s hs u hu=>?_⟩
  exact ⟨(hB _ ⟨(s,u),⟨hs,hu⟩,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hD _ ⟨(s,u),⟨hs,hu⟩,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

omit [DecidableEq A] in
theorem terminalPartition_hasDerivAt (μ:Measure Ω)[IsFiniteMeasure μ]
    (G:SimpleGraph A)(Λ:Finset A)(u:Ω→InterpolationParams A)
    (hu:Measurable u){M:ℝ}(hb:∀ᵐ x ∂μ,‖u x‖≤M)(t:ℂ):
    HasDerivAt (terminalPartition μ G Λ u) (terminalPartitionRate μ G Λ u t) t:=by
  obtain ⟨C,hC,hbound⟩:=interp_loc_bound G Λ t M
  have hme(s:ℂ):Measurable (fun x=>interpWeight G Λ s (u x)):=
    (interpWeight_joint_continuous G Λ).measurable.comp (measurable_const.prodMk hu)
  have hmer(s:ℂ):Measurable (fun x=>interpRate G Λ s (u x)):=
    (interpRate_joint_continuous G Λ).measurable.comp (measurable_const.prodMk hu)
  have hi:Integrable (fun x=>interpWeight G Λ t (u x)) μ:=by
    refine (integrable_const C).mono' (hme t).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    exact (hbound t (Metric.mem_closedBall_self (by norm_num)) (u x) (by simpa using hx)).1
  have hD:∀ᵐ x ∂μ,∀ s∈Metric.closedBall t 1,‖interpRate G Λ s (u x)‖≤C:=by
    filter_upwards [hb] with x hx
    exact fun s hs=>(hbound s hs (u x) (by simpa using hx)).2
  have h:= (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
      (F:=fun s x=>interpWeight G Λ s (u x)) (F':=fun s x=>interpRate G Λ s (u x))
      (Metric.closedBall_mem_nhds t (by norm_num))
      (Eventually.of_forall fun s=>(hme s).aestronglyMeasurable) hi
      (hmer t).aestronglyMeasurable hD (integrable_const C)
      (Eventually.of_forall fun x s _=>interpWeight_hasDerivAt G Λ (u x) s)).2
  exact h

end TruthMines.Results.YangMills4DMassGap.TerminalSignedGas
end
