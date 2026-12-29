module

public import TruthMines.Results.VacuumLens.Controls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact end conditions of a balanced ring with one finite axis
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Example
open Filter Topology Test

/-- The reflected balanced ring of LT (262), (266)–(270)
at angular velocities (3/5,0) before reflection. -/
@[expose] noncomputable def disc : Chain where
  sites := {16/41,400/369}
  rod i := if i=16/41 then (1,0) else (0,1)
  tip := 400/369
  lapse _ := 16/25
  lead := ⟨0,0,0⟩
  time i := if i=16/41 then 0 else 3/4
  free i := if i=16/41 then 64/123 else 0
  axis i := if i=16/41 then 0 else -(5/4)
  oppAxis i := if i=16/41 then 0 else 4/5
  oppFree i := if i=16/41 then 125/123 else 0
  offset := 256/369
  jump := 1
  p := -(3/5)
  f := 0

@[expose] noncomputable def outer : Chain where
  sites := {16/41}
  rod _ := (1,0)
  tip := 16/41
  lapse _ := 0
  lead := ⟨0,0,0⟩
  time _ := 0
  free _ := 0
  axis _ := 3/5
  oppAxis _ := -(3/4)
  oppFree _ := 0
  offset := -(481/369)
  jump := 5/4
  p := 0
  f := 0

@[expose] noncomputable def ringData : Exterior := ⟨16/41,disc,outer,0⟩

private theorem left_conditions :
    disc.Boundary (16/41) outer 0 (-(125/123)) := by
  apply Chain.verify_end <;> norm_num [ringData,disc,outer,Chain.central,Chain.puncture,Chain.corners,Chain.own,Chain.opp,Chain.entry,
    Chain.rowT,Chain.rowF,Chain.dual,Chain.r,Chain.α,Angles.smooth,Chain.form,Entry.eval,Entry.first,Entry.second,
    clock,free,axis,angular]

private theorem right_conditions :
    outer.Boundary (16/41) disc (-(125/123)) (-0) := by
  apply Chain.verify_end <;> norm_num [ringData,disc,outer,Chain.central,Chain.puncture,Chain.corners,Chain.own,Chain.opp,Chain.entry,
    Chain.rowT,Chain.rowF,Chain.dual,Chain.r,Chain.α,Angles.smooth,Chain.form,Entry.eval,Entry.first,Entry.second,
    clock,free,axis,angular]

private theorem inverse_pair (X : ℝ) (hx : X ≠ 0)
    (hh : X ≠ 16/41) (ht : X ≠ 400/369) : ringData.paired X := by
  have h₁ : X*369-400 ≠ 0 := by intro he; apply ht; linarith
  have h₂ : 400-X*369 ≠ 0 := by intro he; apply ht; linarith
  have h₃ : X*41-16 ≠ 0 := by intro he; apply hh; linarith
  have h₄ : 16-X*41 ≠ 0 := by intro he; apply hh; linarith
  have h₅ : 41*X-16 ≠ 0 := by rwa [mul_comm]
  have h₆ : 16-41*X ≠ 0 := by rwa [mul_comm]
  have h₇ : 369*X-400 ≠ 0 := by rwa [mul_comm]
  have h₈ : 400-369*X ≠ 0 := by rwa [mul_comm]
  norm_num [Exterior.paired,Exterior.inverseFrame,toInverse,Chain.matrix,ringData,disc,outer,Chain.form,
    Entry.eval,Chain.puncture,Chain.entry,Chain.own,Chain.opp,clock,free,axis,
    Matrix.det_fin_three,Matrix.adjugate_fin_three,Matrix.ext_iff,Fin.forall_fin_succ]
  repeat' apply And.intro
  all_goals field_simp; ring

theorem ring_ends : ringData.Source 0 (-(125/123)) := by
  refine ⟨by norm_num [ringData],left_conditions,right_conditions,?_,?_⟩
  · simp [ringData,outer]
  · intro X hx hy
    simp [ringData,disc,outer] at hx hy
    apply inverse_pair X _ hx.1 hx.2
    intro he
    apply hy
    simp [he]

end Example

end TruthMines.Results.VacuumLens
