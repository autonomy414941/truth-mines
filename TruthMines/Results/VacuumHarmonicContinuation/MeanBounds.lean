module

public import TruthMines.Results.VacuumHarmonicContinuation.Capacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Turning the two slice energies into scale dependent means -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s r B T' A k : ℝ}
  {x y : Vec3} {f : ℝ → ℝ}

theorem depth_le (hp : p ∈ outer R) : depth p ≤ R :=
  (depth_upper hp).trans (by linarith only [hp.1])

theorem Capacity.pos (h : Capacity g R T' A) : 0 < A := by
  linarith only [h.term.1,h.term.2,h.large]

theorem Capacity.unit (h : Capacity g R T' A) : 1 ≤ A := by
  linarith only [h.term.1,h.term.2,h.large]

theorem reach_strip (hr : Reach R t r) (ht : t ≤ T') (hs : s ∈ Icc 0 r) :
    t-s ∈ Icc (-R) T' :=
  ⟨(hr.time hs).1,(sub_le_self _ hs.1).trans ht⟩

namespace Patch
variable (a : Patch g U R Λ) (hr : Reach R t r) (hx : x ∈ ball t)
  (hd : 0 < depth (point t x))
include a hr hx hd

theorem mean_low {C : ℝ} (hc : 1 ≤ C) (hC : ∀ t ∈ times R, squareCost g 3 t ≤ C)
    (hs : s ∈ Ioc 0 r) : mean g 3 Λ t x s ≤ ballK Λ * C * s^(-3/2:ℝ) := by
  have hs' := Ioc_subset_Icc_self hs
  apply a.mean_square (m := 0) hr hx hd hs' hs.1 (zero_le_one.trans hc)
  rw [spent_zero,pow_zero,one_mul]
  exact (hC _ (hr.time hs')).trans (le_self_pow₀ hc (by decide))

variable (ha : Capacity g R T' A) (ht : t ≤ T') (hk : Scale A (depth (point t x)) k)
include ha ht hk

theorem mean_fourth (hs : s ∈ Ioc 0 r) :
    mean g 4 Λ t x s ≤ ballK Λ * k^2 * s^(-3/2:ℝ) := by
  have hs' := Ioc_subset_Icc_self hs
  apply a.mean_square (m := 3) hr hx hd hs' hs.1 (sq_nonneg _)
  exact (ha.fourth _ (reach_strip hr ht hs')).trans (hk.power.trans_eq (by ring))

theorem mean_fifth (hs : s ∈ Ioc 0 r) :
    mean g 5 Λ t x s ≤ ballK Λ * k^4 * s^(-3/2:ℝ) := by
  have hs' := Ioc_subset_Icc_self hs
  apply a.mean_square (m := 6) hr hx hd hs' hs.1 (by positivity)
  refine (ha.fifth _ (reach_strip hr ht hs')).trans ?_
  rw [show 8 = 4*2 from rfl,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hk.power 2).trans_eq (by ring)

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
