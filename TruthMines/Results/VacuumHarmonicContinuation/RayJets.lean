module

public import TruthMines.Results.VacuumHarmonicContinuation.RayBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One or two derivatives along the backward segments -/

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
theorem path_cont {P : Type*} [TopologicalSpace P] {X Y : P → Vec3} {S : P → ℝ}
    {D : Set P} (a : Patch g U R Λ) (hr : Reach R t r) (n : ℕ)
    (hX : ContinuousOn X D) (hY : ContinuousOn Y D) (hS : ContinuousOn S D)
    (hx : ∀ q ∈ D, X q ∈ ball t) (hy : ∀ q ∈ D, Y q ∈ disk) (hs : ∀ q ∈ D, S q ∈ Icc 0 r) :
    ContinuousOn (fun q => pathMag g n Λ t (X q) (Y q) (S q)) D :=
  (mag_cont a.geo n).comp (track_cont hX hY hS) fun q hq =>
    a.mem (track_mem a.big hr (hx q hq) (hy q hq) (hs q hq))

theorem step_size {x y z : ℝ} {n : ℕ} (hl : 0 < Λ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hn : n = 2 ∨ n = 3 ∨ n = 4) :
    4 * (Λ * (2 * (x * (z + 2^n * (n*(4*(Λ*y*x))))))) ≤
      2*x*(trackK Λ*(z+y*x)) := by
  rcases hn with rfl|rfl|rfl <;>
    apply sub_nonneg.mp <;> unfold trackK <;> push_cast <;> ring_nf <;> positivity

theorem Patch.ray (a : Patch g U R Λ) (hr : Reach R t r) (hx : x ∈ ball t)
    (hy : y ∈ disk) {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 4) :
    RayStep r (trackK Λ) (pathMag g 2 Λ t x y) (pathMag g n Λ t x y)
      (pathMag g (n+1) Λ t x y) := by
  have hc (j : ℕ) : ContinuousOn (pathMag g j Λ t x y) (Icc 0 r) :=
    path_cont a hr j continuousOn_const continuousOn_const continuousOn_id
      (fun _ _ => hx) (fun _ _ => hy) (fun _ h => h)
  refine ⟨hr.radius.le,zero_le_one.trans (track_big a.pos).1,hc n,hc _,hc _,
    fun _ _ => ⟨mag_nn _ _ _,mag_nn _ _ _,mag_nn _ _ _⟩,?_⟩
  intro u hu
  have hp := track_mem a.big hr hx hy (Ioo_subset_Icc_self hu)
  have hd := track_deriv (mag_sq_rate a.geo (a.mem hp) n 0).diff
  have he := a.speed_mag hp (travel_time _ _) (a.travel_causal hp hy) n
  have he' := he.trans (step_size a.pos (mag_nn _ _ _) (mag_nn _ _ _) (mag_nn _ _ _) hn)
  refine ⟨_,hd,?_⟩
  rw [neg_mul,neg_mul]
  exact neg_le_neg ((le_abs_self _).trans he')

namespace Data
variable (b : Data g U R Λ f) (hB : boundedOffset g R f B)
  (hr : Reach R t r) (hx : x ∈ ball t) (hy : y ∈ disk)
include b hB hr hx hy

theorem ray_Y :
    mag g 2 (point t x) ≤ pathK Λ B * pathMag g 2 Λ t x y r +
      pathK Λ B * trackK Λ * ∫ s in (0:ℝ)..r, pathMag g 3 Λ t x y s := by
  have he := (b.ray hr hx hy (n := 2) (by simp)).once (fun _ hs => b.ray_growth hB hr hx hy hs)
  simpa only [pathMag,track_start] using he

theorem ray_S :
    mag g 3 (point t x) ≤ pathK Λ B *
      (pathMag g 3 Λ t x y r + trackK Λ*r*pathMag g 4 Λ t x y r) +
      pathK Λ B * trackK Λ^2 * ∫ s in (0:ℝ)..r, s*pathMag g 5 Λ t x y s := by
  have he := (b.ray hr hx hy (n := 3) (by simp)).twice
    (b.ray hr hx hy (n := 4) (by simp)) (fun _ hs => b.ray_growth hB hr hx hy hs)
  simpa only [pathMag,track_start] using he

end Data

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
