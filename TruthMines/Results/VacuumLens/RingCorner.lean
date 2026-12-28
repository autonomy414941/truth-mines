module

public import TruthMines.Results.VacuumLens.RingEnds
public import TruthMines.Results.VacuumLens.EntryAtPole
public import TruthMines.Results.VacuumLens.Classify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Period at the balanced ring corner
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Example
open Test

private theorem disc_jet : -deriv ringData.ff disc.tip = 1/disc.r := by
  let u := disc.entry (16/41) outer disc.rowF disc.rowF
  have hd := (u.derivative (s := disc.sites) (t := outer.sites) (h := 16/41)
    (x := 400/369) (by norm_num) (by norm_num [u,disc,outer,Chain.puncture,Chain.entry,Chain.own,Chain.opp,Chain.rowF])
    (by norm_num [u,disc,outer,Chain.puncture,Chain.entry,Chain.own,Chain.opp,Chain.rowF])).deriv
  change -deriv (u.eval disc.sites outer.sites (16/41)) (400/369) = _
  rw [hd]
  norm_num [u,disc,outer,Chain.puncture,Chain.entry,Chain.own,Chain.opp,Chain.rowF,Chain.r]

theorem ring_match : ringData.Balance := by
  constructor
  · have hl := ring_ends.ff_slope (by norm_num [ringData,disc])
    rw [show ringData.A = disc from rfl,disc_jet] at hl
    have he : ringData.neighbour = ringData.ff := by
      funext X
      rw [Exterior.neighbour_expansion]
      simp [ringData]
    rw [he]
    exact hl
  · norm_num [ringData,disc,Chain.inside]
    rintro t ht (rfl|he) _ h
    · exact (lt_irrefl _ h).elim
    · exact (ht he).elim

private theorem signs :
    ringData.A.Signs ringData.B ringData.h ∧ ringData.B.Signs ringData.A ringData.h := by
  norm_num [Chain.Signs,Side.poles,Slots.second,Slots.lead,Slots.residue,Chain.slots,
    ringData,disc,outer,Matrix.trace,Fin.sum_univ_three,Chain.own,Chain.opp,Chain.basis,clock,free,axis]

theorem ring_mem :
    ∃ e : Rods, e.Admissible ∧ e.h ≠ 0 ∧ e.diagram = ([(0,1),(1,0)],[(1,0)],0) := by
  have ha : ringData.Admissible := by
    refine ⟨?_,?_,?_,⟨_,_,ring_ends⟩,fun _ => ring_match⟩
    · norm_num [ringData,Chain.lattice,Side.lattice,disc,index]
    · simp [ringData,outer,Chain.lattice,Side.lattice]
    · norm_num [ringData,disc,Chain.inside]
      intro t ht h _
      simp [h.resolve_right ht]
  refine ⟨ringData.rods,Exterior.recover (e := ringData) ha signs.1 signs.2 rfl rfl rfl,by norm_num [Exterior.rods,ringData],ha.cases.resolve_left ?_⟩
  intro he
  have hd := congrArg (fun z => z.2.2) he
  norm_num [Exterior.diagram,ringData,disc,outer,index] at hd

end Example

end TruthMines.Results.VacuumLens
