module

public import TruthMines.Results.VacuumHarmonicContinuation.LowSquare
public import TruthMines.Results.VacuumCumulativeContinuation.GeometricAverages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Backward timelike and null line segments in the larger cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {R Λ t s r B : ℝ} {x y : Vec3} {f : ℝ → ℝ}
def track (Λ t : ℝ) (x y : Vec3) (s : ℝ) := point (t-s) (x+s • Λ⁻¹ • y)

def travel (Λ : ℝ) (y : Vec3) : Direction := fun i => -point (-1) (Λ⁻¹ • y) i

def pathMag (g : Sym2Field4) (r : ℕ) (Λ t : ℝ) (x y : Vec3) (s : ℝ) :=
  mag g r (track Λ t x y s)

theorem track_start (Λ t : ℝ) (x y : Vec3) : track Λ t x y 0 = point t x := by
  simp [track]

theorem travel_time (Λ : ℝ) (y : Vec3) : travel Λ y 0 = 1 := by
  change -(-1:ℝ) = 1
  ring

theorem travel_space (Λ : ℝ) (y : Vec3) : velocity (travel Λ y) = -(Λ⁻¹ • y) := by
  ext i
  rfl

theorem travel_small (hl : 2 ≤ Λ) (hy : y ∈ disk) : ‖Λ⁻¹ • y‖ ≤ Λ⁻¹ := by
  have hp : 0 < Λ := by linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  exact mul_le_of_le_one_right (inv_pos.mpr hp).le (by simpa using hy)

theorem track_ball (hl : 2 ≤ Λ) (hx : x ∈ ball t) (hy : y ∈ disk) (hs : 0 ≤ s) :
    x+s • Λ⁻¹ • y ∈ ball (t-s) := by
  rw [ball_iff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  have hv := (travel_small hl hy).trans (inv_le_one_of_one_le₀ (by linarith : 1 ≤ Λ))
  linarith only [ball_iff.mp hx,hs,mul_le_of_le_one_right hs hv]

theorem track_mem (hl : 2 ≤ Λ) (hr : Reach R t r) (hx : x ∈ ball t)
    (hy : y ∈ disk) (hs : s ∈ Icc 0 r) : track Λ t x y s ∈ outer R :=
  point_outer (hr.time hs) (track_ball hl hx hy hs.1)

theorem Patch.travel_causal {p : V} (a : Patch g U R Λ) (hp : p ∈ outer R)
    (hy : y ∈ disk) : causal (g p) (travel Λ y) := by
  apply a.margin.slow p hp _ (by rw [travel_time]; exact zero_le_one)
  rw [travel_space,norm_neg,travel_time,mul_one]
  exact travel_small a.big hy

theorem track_deriv {F : V → ℝ} (hF : DifferentiableAt ℝ F (track Λ t x y s)) :
    HasDerivAt (fun u => F (track Λ t x y u))
      (-slope (travel Λ y) F (track Λ t x y s)) s := by
  simp only [slope,travel,neg_mul,Finset.sum_neg_distrib,neg_neg]
  exact path_deriv hF

theorem track_cont {α : Type*} [TopologicalSpace α] {X Y : α → Vec3} {S : α → ℝ}
    {D : Set α} (hX : ContinuousOn X D) (hY : ContinuousOn Y D) (hS : ContinuousOn S D) :
    ContinuousOn (fun z => track Λ t (X z) (Y z) (S z)) D :=
  point_cont.comp_continuousOn (f := fun z => (t-S z,X z+S z • Λ⁻¹ • Y z)) (by fun_prop)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
