module

public import TruthMines.Results.VacuumLens.Controls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A puncture with spherical horizon directions
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


namespace Example.Extreme
open Test

/-- Extremal Myers–Perry in mass units with J = (9/25,16/25). -/
private noncomputable def first : Chain where
  sites := {0}
  rod _ := (0,1)
  tip := 0
  lapse _ := 0
  lead := ⟨4/5,-36/125,4/5⟩
  time _ := -9/40
  free _ := 81/1000
  axis _ := 41/40
  jump := -17/15
  oppFree _ := 272/375
  oppAxis _ := -8/15
  offset := -9/25
  p := 0
  f := 0

private noncomputable def last : Chain where
  sites := {0}
  rod _ := (1,0)
  tip := 0
  lapse _ := 0
  lead := ⟨3/5,-48/125,-3/5⟩
  time _ := -8/15
  free _ := 128/375
  axis _ := -17/15
  jump := -41/40
  oppFree _ := 369/1000
  oppAxis _ := 9/40
  offset := -16/25
  p := 0
  f := 0

private noncomputable def point : Exterior := ⟨0,first,last,0⟩

private theorem sphere_ends : point.Source (9/25) (16/25) := by
  refine ⟨le_rfl,?_,?_,?_,?_⟩
  · apply Chain.verify_end <;>
      norm_num [point,first,last,Chain.central,Chain.puncture,Chain.corners,Chain.own,
        Chain.opp,Chain.entry,Entry.first,Entry.second,clock,free,axis]
  · apply Chain.verify_end <;>
      norm_num [point,first,last,Chain.central,Chain.puncture,Chain.corners,Chain.own,
        Chain.opp,Chain.entry,Entry.first,Entry.second,clock,free,axis]
  · simp [point,last]
  · intro X hx _
    simp [point,first] at hx
    norm_num [Exterior.paired,Exterior.inverseFrame,toInverse,Chain.matrix,point,first,last,Chain.form,
      Entry.eval,Chain.puncture,Chain.entry,Chain.own,Chain.opp,clock,free,axis,
      Matrix.det_fin_three,Matrix.adjugate_fin_three,Matrix.ext_iff,Fin.forall_fin_succ]
    repeat' apply And.intro
    all_goals field_simp; ring

private theorem signs :
    point.A.Signs point.B point.h ∧ point.B.Signs point.A point.h := by
  norm_num [Chain.Signs,Side.poles,Slots.second,Slots.lead,Slots.residue,Chain.slots,
    point,first,last,Matrix.trace,Fin.sum_univ_three,Chain.own,Chain.opp,Chain.basis,clock,free,axis]

theorem sphere_mem :
    ∃ e : Rods, e.Admissible ∧ e.h = 0 ∧ e.diagram = ([(0,1)],[(1,0)],1) := by
  refine ⟨point.rods,Exterior.recover (e := point) ⟨?_,?_,?_,⟨_,_,sphere_ends⟩,?_⟩ signs.1 signs.2 rfl rfl rfl,rfl,?_⟩
  · simp [point,Chain.lattice,Side.lattice,first]
  · simp [point,Chain.lattice,Side.lattice,last]
  · simp [point,first,Chain.inside]
  · simp [point,first]
  · norm_num [Rods.diagram,Exterior.rods,point,first,last,index]

end Example.Extreme

end TruthMines.Results.VacuumLens
