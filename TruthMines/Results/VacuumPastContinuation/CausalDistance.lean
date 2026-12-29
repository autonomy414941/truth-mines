module

public import TruthMines.Results.VacuumPastContinuation.CausalSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating the speed estimate between two causally ordered points -/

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

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} (B : Bounds P S₀ c D A)

include B

theorem Bounds.distance {K : ℝ} (hk : 1 ≤ K)
    (h : ∀ p ∈ futurePart P S₀ D, Pinch (form P c.symm (c p)) K)
    {p q : X} (hp : p ∈ futurePart P S₀ D) (hq : q ∈ D) (hr : reaches P p q) (i : Idx) :
    |c q i - c p i| ≤ K * (c q 0 - c p 0) := by
  obtain ⟨a,b,γ,hab,hγ,rfl,rfl⟩ := (reaches_iff P B.marked).mp hr
  obtain ⟨L,hL⟩ := (compatible_chart_props_of_isFutureCausalSegment
    (asDevelopment P B.marked) ((compatible_iff P).mp B.ok) hγ le_rfl hab.le le_rfl
    (fun s _ => B.source (γ s))).1
  have hft := (lipschitzOnWith_spacetimePt4_ftc hab.le hL).2
  let f (j : Idx) := deriv (fun s => c (γ s) j)
  have h₁ (j : Idx) : (∫ s in Ioc a b, f j s) = c (γ b) j - c (γ a) j :=
    (intervalIntegral.integral_of_le hab.le).symm.trans (hft j).2
  rw [← h₁ i,← h₁ 0,← MeasureTheory.integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae (hft i).1.1.norm ((hft 0).1.1.const_mul K) ?_
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b))]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [B.speed hk h hγ hp hq] with s hs hm
  exact (Real.norm_eq_abs _).trans_le (hs hm i)

end Geometry

end TruthMines.Results.VacuumPastContinuation
