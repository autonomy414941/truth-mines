module

public import TruthMines.Results.VacuumCurvatureContinuation.MixedSymbols
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The normal derivative needs only the mixed symbols -/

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

theorem axis_spatial (g : Tensor) (q : V) (j : Fin 3) : adapted g q j.succ 0 = 0 :=
  (congrFun (initLorentzFrame4_spatialIdx4 g q j) 0).trans (spatialEmbed4_zero _)

theorem spatial_entry (g : Tensor) (q : V) (a : Idx) (j : Fin 3) :
    covDerivVec4 g (fun p => adapted g p j.succ) q a 0 =
      ∑ b : Fin 3, christoffel4 g q 0 a b.succ * adapted g q j.succ b.succ := by
  unfold covDerivVec4
  rw [show (fun p => adapted g p j.succ 0) = fun _ => (0:ℝ) from funext fun p => axis_spatial g p j,
    Fin.sum_univ_succ]
  simp [pderivE4,axis_spatial]

include W

theorem read_time (hq : q ∈ cone R) (x : Col) :
    let g := dev.pullbackMetric Φ
    coeff g q 0 x = admLapse4 g q * x 0 := by
  intro g
  rw [coeff,show TruthMines.Results.VacuumCumulativeContinuation.sign 0 = -1 from rfl,neg_one_mul]
  exact Energy.normal_flux W hq x

theorem omega_estimate (hl : 2 ≤ Λ) (hq : q ∈ cone R)
    (hb : ∀ a : Idx, ∀ i : Fin 3, |christoffel4 (dev.pullbackMetric Φ) q 0 a i.succ| ≤ B)
    (a : Idx) (j : Fin 3) :
    |omega (dev.pullbackMetric Φ) q a j.succ 0| ≤ Λ * (3 * (B * (4*Λ^2))) := by
  rw [omega,read_time W hq,spatial_entry]
  refine bound_mul ?_ (sum_abs3 (fun i => bound_mul (hb a i) ((axis_estimates hl W hq).1 _ _)))
  rw [abs_of_pos (lapse_pos W hq)]
  exact (W.lapse_bounds _ hq).2.2

def cost (Λ B : ℝ) := 4 * (4*Λ^2 * (Λ * (3 * (B * (4*Λ^2)))))

theorem shape_estimate (hl : 2 ≤ Λ) (hq : q ∈ cone R) (hp : 0 < B)
    (hb : ∀ a : Idx, ∀ i : Fin 3, |christoffel4 (dev.pullbackMetric Φ) q 0 a i.succ| ≤ B)
    (a b : Idx) :
    |shape (dev.pullbackMetric Φ) q a b| ≤ cost Λ B := by
  have h := window_region dev W
  cases b using Fin.cases with
  | zero =>
    rw [h.shape_zero (adm_pt W hq),abs_zero]
    have hx : 0 < Λ := by linarith
    unfold cost
    positivity
  | succ j =>
    rw [h.shape_coeff (adm_pt W hq),gamma]
    exact sum_abs4 fun i => bound_mul ((axis_estimates hl W hq).1 _ _)
      (omega_estimate W hl hq hb i j)

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
