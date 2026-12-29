module

public import TruthMines.Results.VacuumLens.EntryInfinity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular values, derivatives and residues of the exterior entries
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

open Filter Topology
theorem corner_away {h x : ℝ} (hh : 0 ≤ h) (hx : h < x) :
    x*(x-h) ≠ 0 := mul_ne_zero (hh.trans_lt hx).ne' (sub_ne_zero.mpr hx.ne')

theorem opposite_away {h x : ℝ} (hh : 0 ≤ h) (hx : h < x) :
    (h-x)*(h-x-h) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hx.ne) (by linarith)

namespace Entry

variable {s t : Finset ℝ} {h x : ℝ}

private theorem hasDerivative (c a x : ℝ) (hz : x=a → c=0) :
    HasDerivAt (fun X : ℝ => c/(X-a)) (-c/(x-a)^2) x := by
  by_cases he : x = a
  · rw [hz he]
    simpa using (hasDerivAt_const x (0:ℝ))
  have hm : HasDerivAt (fun y : ℝ => y-a) 1 x := (hasDerivAt_id' x).sub_const a
  simpa [neg_div] using! (hasDerivAt_const x c).div hm (sub_ne_zero.mpr he)

private theorem extra_deriv (c : ℝ) (hd : x*(x-h) ≠ 0) :
    HasDerivAt (fun X => c/(X*(X-h))) (-c*(2*x-h)/(x*(x-h))^2) x := by
  have hp : HasDerivAt (fun X => X*(X-h)) (2*x-h) x := by
    convert (hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub_const h) using 1
    ring
  convert (hasDerivAt_const x c).div hp hd using 1
  ring

theorem derivative (u : Entry) (hd : x*(x-h) ≠ 0) (hl : ∀ i ∈ s, x=i → u.near i=0)
    (hr : ∀ j ∈ t, x=h-j → u.far j=0) :
    HasDerivAt (u.eval s t h) (u.slope +
      (∑ i ∈ s, -u.near i/(x-i)^2) + (∑ j ∈ t, -u.far j/(x-(h-j))^2) +
      -u.extra*(2*x-h)/(x*(x-h))^2) x := by
  have hc : HasDerivAt (fun w => u.slope*w+u.base) u.slope x := by
    simpa using ((hasDerivAt_id' x).const_mul u.slope).add_const u.base
  exact ((hc.add (HasDerivAt.fun_sum fun i hi => hasDerivative _ _ _ (hl i hi))).add
    (HasDerivAt.fun_sum fun j hj => hasDerivative _ _ _ (hr j hj))).add (extra_deriv _ hd)

theorem finite (u : Entry) (hl : u.near x=0)
    (hr : ∀ j ∈ t, x ≠ h-j) (hc : x*(x-h) ≠ 0) :
    Tendsto (u.eval s t h) (𝓝[≠] x) (𝓝 (u.eval s t h x)) := by
  have hd := u.derivative (s := s) (x := x) hc
    (fun i _ hi => by rwa [← hi]) (fun j hj he => ((hr j hj) he).elim)
  exact hd.continuousAt.continuousWithinAt

theorem near_residue (u : Entry) (hx : x ∈ s)
    (hr : ∀ j ∈ t, x ≠ h-j) (hc : x*(x-h) ≠ 0) :
    Tendsto (fun w => (w-x)*u.eval s t h w) (𝓝[≠] x) (𝓝 (u.near x)) := by
  have hd := u.derivative (s := s.erase x) (x := x) hc
    (fun i hi he => ((mem_erase.mp hi).1 he.symm).elim)
    (fun j hj he => ((hr j hj) he).elim)
  have h₁ : Tendsto (fun w => w-x) (𝓝[≠] x) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({x}ᶜ : Set ℝ)) ((tendsto_id (x := 𝓝 x)).sub_const x))
  have h₂ : Tendsto (fun w => u.near x+(w-x)*u.eval (s.erase x) t h w)
      (𝓝[≠] x) (𝓝 (u.near x)) := by
    simpa only [zero_mul,add_zero] using
      (h₁.mul (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).const_add (u.near x)
  refine h₂.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hn := sub_ne_zero.mpr (show w ≠ x from hw)
  unfold eval
  rw [← add_sum_erase s (fun i => u.near i/(w-i)) hx]
  field_simp
  ring

end Entry

end TruthMines.Results.VacuumLens
