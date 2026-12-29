module

public import TruthMines.Results.VacuumCurvatureContinuation.NormalSymbol
public import TruthMines.Results.VacuumCumulativeContinuation.Continuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # Bounding the full observer deformation in the new window -/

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

variable {X : Type*} [TopologicalSpace X] {dev : VacuumDevelopment4 X}
  {Φ : V → X} {R Λ B : ℝ} {q : V} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)

def shapeBound (Λ B : ℝ) := Real.sqrt (∑ _x : Fin 2 → Idx, cost Λ B ^ 2)

include W

theorem deformation (hl : 2 ≤ Λ) (hq : q ∈ cone R) (hp : 0 < B)
    (hb : ∀ a : Idx, ∀ i : Fin 3, |christoffel4 (dev.pullbackMetric Φ) q 0 a i.succ| ≤ B) :
    observerDeformationNorm4 (dev.pullbackMetric Φ) q ≤ shapeBound Λ B := by
  have h := window_region dev W
  have ha := adm_pt W hq
  rw [← h.deform_norm ha,genObserverNorm4,h.square_norm ha]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro I _
  have he : I = Fin.cons (I 0) ![I 1] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact sq_le_sq.mpr ((shape_estimate W hl hq hp hb _ _).trans (le_abs_self _))

theorem shape_budget (hl : 2 ≤ Λ) (hp : 0 < B)
    (hb : ∀ q ∈ cone R, ∀ a : Idx, ∀ i : Fin 3,
      |christoffel4 (dev.pullbackMetric Φ) q 0 a i.succ| ≤ B) :
    LogBudget (dev.pullbackMetric Φ) R (threshold (4*Λ)) := by
  let g := dev.pullbackMetric Φ
  have hu (t : ℝ) (ht : t ∈ times R) : high g t ≤ shapeBound Λ B := by
    have h₀ : (0 : Space) ∈ ballAt t := Metric.mem_closedBall_self (neg_nonneg.mpr ht.2.le)
    apply csSup_le ((Set.nonempty_of_mem h₀).image _)
    rintro _ ⟨x,hx,rfl⟩
    exact deformation W hl (cone_pt ht hx) hp (hb _ (cone_pt ht hx))
  refine ⟨R*shapeBound Λ B,fun t ht => ?_⟩
  have hz : spent g R t ≤ ∫ _u in (-R)..t, shapeBound Λ B :=
    intervalIntegral.integral_mono_on ht.1 ((high_cont W ht).intervalIntegrable_of_Icc ht.1)
      intervalIntegrable_const (fun _ hs => hu _ (in_past ht hs))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hz
  have hh := threshold_pos (show 2 ≤ 4*Λ by linarith)
  have hs : 1 ≤ R/(-t) := (one_le_div (neg_pos.mpr ht.2)).mpr (neg_le.mp ht.1)
  exact hz.trans ((mul_le_mul_of_nonneg_right (by linarith [ht.2] : t - -R ≤ R)
    (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right (mul_nonneg hh.le (Real.log_nonneg hs))))

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
