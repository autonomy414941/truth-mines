module

public import TruthMines.Results.AdderRate.Trajectories

/-!
# Exact sign checks for the two polynomial trajectories
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

namespace Data

open Poly

/-- All tests use integer coefficients. The common denominators are positive.
The bound on the tilt derivative uses gap, and the bound on the quadratic
field uses headroom. -/
structure Certified (f : Path) : Prop where
  p0 : f.p.check = true
  p1 : (frac 3 5 - f.p).check = true
  r0 : f.R.check = true
  r1 : (frac 1 2 - f.R).check = true
  c0 : (f.C-1).check = true
  c1 : (frac 3 2 - f.C).check = true
  d0 : f.D.check = true
  t0 : f.tax.check = true
  gap : f.gap.check = true
  room : f.headroom.check = true

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem biased_certified : Certified biased := by
  constructor <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reflected_certified : Certified reflected := by
  constructor <;> decide +kernel

structure Bounds (f : Path) (x : ℝ) : Prop where
  p0 : 0 ≤ f.p.val x
  p1 : f.p.val x ≤ 3/5
  r0 : 0 ≤ f.R.val x
  r1 : f.R.val x ≤ 1/2
  c0 : 1 ≤ f.C.val x
  c1 : f.C.val x ≤ 3/2
  d0 : 0 ≤ f.D.val x
  t0 : 0 ≤ f.tax.val x
  gap : 0 ≤ f.gap.val x
  room : 0 ≤ f.headroom.val x

theorem Certified.bounds {f : Path} (h : Certified f) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Bounds f x := by
  have hn := hx.1
  have hu := hx.2
  refine ⟨nonneg h.p0 hn hu, ?_, nonneg h.r0 hn hu, ?_, ?_, ?_,
    nonneg h.d0 hn hu, nonneg h.t0 hn hu, nonneg h.gap hn hu, nonneg h.room hn hu⟩
  · have hh := Poly.le h.p1 hn hu
    norm_num [val_frac] at hh
    exact hh
  · have hh := Poly.le h.r1 hn hu
    norm_num [val_frac] at hh
    exact hh
  · have hh := Poly.le h.c0 hn hu
    norm_num [val_nat] at hh
    exact hh
  · have hh := Poly.le h.c1 hn hu
    norm_num [val_frac] at hh
    exact hh

end Data

end TruthMines.Results.AdderRate
