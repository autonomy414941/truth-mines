module

public import TruthMines.Results.VacuumCumulativeContinuation.MagneticControl
public import TruthMines.Results.VacuumCumulativeContinuation.QuarticTrace
public import TruthMines.Results.VacuumCumulativeContinuation.Sources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two regimes at first derivative order, selected by instantaneous normal deformation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

structure SafeSlice (g : Sym2Field4) (t A X : ℝ) : Prop where
  positive : 0 < A
  base : (body t).ltwo (curv g 0 t) ≤ A
  first : (body t).ltwo (curv g 1 t) ≤ X
  radius : (-t)⁻¹ * A ≤ X
  small : A * quartic g t ≤ X^2

variable {A X : ℝ}

theorem SafeSlice.nonneg (h : SafeSlice g t A X) : 0 ≤ X :=
  ((body _).ltwo_nn _).trans h.first

theorem SafeSlice.spike (h : SafeSlice g t A X) (he : X ≤ high g t * A) :
    quartic g t ≤ high g t * X := by
  apply le_of_mul_le_mul_left _ h.positive
  exact h.small.trans ((sq X).trans_le
    ((mul_le_mul_of_nonneg_right he h.nonneg).trans_eq (by ring)))

theorem magnetic_all (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (h : SafeSlice (dev.pullbackMetric Φ) t A X) :
    let g := dev.pullbackMetric Φ
    quarticB g t ≤ (magConstant Λ + 9) * high g t * X := by
  intro g
  have hn : 0 ≤ high g t := high_nn W ht
  have hx := h.nonneg
  rcases le_total (high g t * A) X with hg | hg
  · exact (magnetic_control hΛ W ht h.base h.first h.radius hg).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hn) hx)
  have hc := magConstant_nn hΛ
  exact (quartic_magnetic W ht).trans ((mul_le_mul_of_nonneg_left (h.spike hg)
    (by norm_num : (0:ℝ) ≤ 9)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) hn) hx))

def interiorCost (Λ : ℝ) := Λ^3 * (324 * (magConstant Λ + 9) + (2880 + 3456))

theorem interiorCost_nn (hΛ : 2 ≤ Λ) : 0 ≤ interiorCost Λ := by
  have hl : 0 < Λ := by linarith
  have hc := magConstant_nn hΛ
  unfold interiorCost
  positivity

theorem interior_all (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (h : SafeSlice (dev.pullbackMetric Φ) t A X) :
    let g := dev.pullbackMetric Φ
    (body t).total (production g (corrected g) t) ≤ interiorCost Λ * high g t * X^2 := by
  intro g
  have hn : 0 ≤ high g t := high_nn W ht
  have hl : 0 < Λ := by linarith
  have hi := improved_production hΛ W ht h.base h.first
  have h₁ := mul_le_mul_of_nonneg_left (magnetic_all hΛ W ht h) h.nonneg
  have h₂ := mul_le_mul_of_nonneg_left h.small (show 0 ≤ 3456 * high g t by positivity)
  refine hi.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 324))
    (add_le_add le_rfl h₂)) (show 0 ≤ Λ^3 by positivity)).trans_eq ?_)
  unfold interiorCost g
  ring

def quietCost (Λ : ℝ) := 1512 * Real.sqrt (6*Λ^5) *
  (euclideanConstant * (36 * (576 * Λ^2 * 2) + 3)^2)

def spikeCost (Λ : ℝ) := 648 * Λ^5 * (3 + 9*(576*Λ^2*2))

theorem quietCost_nn (Λ : ℝ) : 0 ≤ quietCost Λ := by
  have hc := euclidean_nonneg
  unfold quietCost
  positivity

theorem spikeCost_nn (hΛ : 2 ≤ Λ) : 0 ≤ spikeCost Λ := by
  have hl : 0 < Λ := by linarith
  unfold spikeCost
  positivity

end TruthMines.Results.VacuumCumulativeContinuation
