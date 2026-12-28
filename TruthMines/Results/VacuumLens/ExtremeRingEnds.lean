module

public import TruthMines.Results.VacuumLens.Controls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary data for a ring with zero horizon rod length
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Example.Extreme
open Filter Topology Test

/-- Extremal balanced ring with J = (-3/20,-59/60) in the reflected frame.
The unreflected angular velocities are (3/5,-41/15). -/
@[expose] noncomputable def disc : Chain where
  sites := {0,8/9}
  rod i := if i=0 then (1,0) else (0,1)
  tip := 8/9
  lapse _ := 16/25
  lead := ⟨1/2,881/3000,-3/10⟩
  time i := if i=0 then -21/16 else 3/4
  free i := if i=0 then 14299/24000 else 9/80
  axis i := if i=0 then 63/80 else -5/4
  oppAxis i := if i=0 then 9/20 else -4/5
  oppFree i := if i=0 then -6943/6000 else 9/125
  offset := 431/900
  jump := -5/4
  p := -3/5
  f := -9/100

@[expose] noncomputable def outer : Chain where
  sites := {0}
  rod _ := (1,0)
  tip := 0
  lapse _ := 0
  lead := ⟨1/2,1619/3000,3/10⟩
  time _ := -3/4
  free _ := -247/400
  axis _ := 3/4
  oppAxis _ := 87/80
  oppFree _ := 2417/8000
  offset := -1331/900
  jump := -29/16
  p := 0
  f := 0

@[expose] noncomputable def ringData : Exterior := ⟨0,disc,outer,0⟩

private theorem left_conditions :
    disc.Boundary 0 outer (-3/20) (-59/60) := by
  apply Chain.verify_end <;> norm_num [ringData,disc,outer,Chain.central,Chain.puncture,Chain.corners,Chain.own,Chain.opp,Chain.entry,
    Chain.rowT,Chain.rowF,Chain.dual,Chain.r,Chain.α,Angles.smooth,Chain.form,Entry.eval,Entry.first,Entry.second,
    clock,free,axis,angular]

private theorem right_conditions :
    outer.Boundary 0 disc (-59/60) (-(-3/20)) := by
  apply Chain.verify_end <;> norm_num [ringData,disc,outer,Chain.central,Chain.puncture,Chain.corners,Chain.own,Chain.opp,Chain.entry,
    Chain.rowT,Chain.rowF,Chain.dual,Chain.r,Chain.α,Angles.smooth,Chain.form,Entry.eval,Entry.first,Entry.second,
    clock,free,axis,angular]

private theorem inverse_pair (X : ℝ) (hx : X ≠ 0)
    (ht : X ≠ 8/9) : ringData.paired X := by
  have h₁ : X*9-8 ≠ 0 := by intro he; apply ht; linarith
  have h₂ : 8-X*9 ≠ 0 := by intro he; apply ht; linarith
  have h₃ : 9*X-8 ≠ 0 := by rwa [mul_comm]
  have h₄ : 8-9*X ≠ 0 := by rwa [mul_comm]
  have h₅ : -X + 8/9 = -(X-8/9) := by ring
  norm_num [Exterior.paired,Exterior.inverseFrame,toInverse,Chain.matrix,ringData,disc,outer,Chain.form,
    Entry.eval,Chain.puncture,Chain.entry,Chain.own,Chain.opp,clock,free,axis,
    Matrix.det_fin_three,Matrix.adjugate_fin_three,Matrix.ext_iff,Fin.forall_fin_succ]
  simp only [h₅]
  repeat' apply And.intro
  all_goals field_simp; ring

theorem ring_ends : ringData.Source (-3/20) (-59/60) := by
  refine ⟨by norm_num [ringData],left_conditions,right_conditions,?_,?_⟩
  · simp [ringData,outer]
  · intro X hx _
    simp [ringData,disc] at hx
    exact inverse_pair X hx.1 hx.2

end Example.Extreme

end TruthMines.Results.VacuumLens
