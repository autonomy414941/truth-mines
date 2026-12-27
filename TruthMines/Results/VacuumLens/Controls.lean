module

public import TruthMines.Results.VacuumLens.Factors
public import TruthMines.Results.VacuumLens.Realization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checking data at infinity by exact partial fractions
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

open Filter Topology
namespace Chain
open Test

theorem verify_end (A B : Chain) (h jf ja : ℝ)
    (hh₀ : 0 ≤ h) (hc : A.central h B)
    (ht : A.tip ∈ A.sites) (hh : h ∈ A.sites)
    (hpos : ∀ i ∈ A.sites, h ≤ i ∧ i ≤ A.tip)
    (hr : ∀ i ∈ A.corners h, 0 < A.lapse i)
    (hl : ∀ i ∈ A.corners h, B.form h A clock clock (h-i) = 1/A.lapse i^2)
    (hs : h < A.tip → ∀ i ∈ B.sites, A.tip ≠ h-i)
    (htime : h < A.tip → A.form h B A.rowT A.rowT A.tip = A.r^2)
    (hmix : h < A.tip → A.form h B A.rowT A.rowF A.tip = 0)
    (hang : h < A.tip → A.form h B A.rowF A.rowF A.tip = 0)
    (hu : h < A.tip → A.axis A.tip ^ 2 = 1/(A.α*A.r))
    (h₀ : h < A.tip → A.own A.rowT A.tip = 0)
    (h₁ : h < A.tip → A.own A.rowF A.tip = 0)
    (hm : (A.entry h B clock clock).first A.sites B.sites = -1)
    (hf : (A.entry h B clock Test.free).first A.sites B.sites = jf)
    (ha : (A.entry h B clock Test.axis).first A.sites B.sites = 0)
    (ha' : (A.entry h B clock Test.axis).second A.sites B.sites h = ja)
    (haa : (A.entry h B Test.axis Test.axis).first A.sites B.sites = 1) :
    A.Boundary h B jf ja := by
  refine ⟨hc,ht,hh,hpos,hr,hl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hx
    rw [← htime hx]
    exact (regular_row (h₀ hx) (hs hx) (corner_away hh₀ hx)).continuousAt.continuousWithinAt
  · intro hx
    rw [← hmix hx]
    exact (regular_row (h₀ hx) (hs hx) (corner_away hh₀ hx)).continuousAt.continuousWithinAt
  · intro hx
    rw [← hang hx]
    exact (regular_row (h₁ hx) (hs hx) (corner_away hh₀ hx)).continuousAt.continuousWithinAt
  · intro hx
    have hn : (A.entry h B Test.axis Test.axis).near A.tip = 1/(A.α*A.r) := by
      simp only [entry,own,Test.axis,zero_mul,zero_add,one_mul,← sq,hu hx]
    rw [← hn]
    exact (A.entry h B Test.axis Test.axis).near_residue ht (hs hx) (corner_away hh₀ hx)
  · simpa only [hm,show (A.entry h B clock clock).base=1 by simp [entry,clock]] using!
      (A.entry h B clock clock).leading A.sites B.sites h (by simp [entry,clock])
  · rw [← hf]
    exact (A.entry h B clock Test.free).zero_leading _ _ _
      (by simp [entry,clock]) (by simp [entry,clock,Test.free])
  · rw [← ha']
    exact (A.entry h B clock Test.axis).zero_next _ _ _
      (by simp [entry,clock]) (by simp [entry,clock,Test.axis]) ha
  · rw [← haa]
    exact (A.entry h B Test.axis Test.axis).zero_leading _ _ _
      (by simp [entry,Test.axis]) (by simp [entry,Test.axis])

end Chain

namespace Example
open Test

/-- The two diagonal end matrices of the static Myers–Perry member
in the respective local orders are diag(1-1/X, -X, 1/(X-1)). -/
private noncomputable def axisEnd (v : ℤ × ℤ) : Chain where
  sites := {1}
  rod _ := v
  tip := 1
  lapse _ := 0
  lead := ⟨0,0,0⟩
  time _ := 0
  free _ := 0
  axis _ := 1
  oppAxis _ := 0
  oppFree _ := 0
  offset := 0
  jump := 1
  p := 0
  f := 0

private theorem axis_end (v u : ℤ × ℤ) :
    (axisEnd v).Boundary 1 (axisEnd u) 0 0 := by
  apply Chain.verify_end <;>
    norm_num [axisEnd,Chain.central,Chain.puncture,Chain.corners,Chain.own,Chain.opp,Chain.entry,Entry.first,Entry.second,
      clock,free,axis]

private noncomputable def ball : Exterior :=
  ⟨1,axisEnd (0,1),axisEnd (1,0),0⟩

private theorem signs :
    ball.A.Signs ball.B ball.h ∧ ball.B.Signs ball.A ball.h := by
  norm_num [Chain.Signs,Side.poles,Slots.second,Slots.lead,Slots.residue,Chain.slots,
    ball,axisEnd,Matrix.trace,Fin.sum_univ_three,Chain.own,Chain.opp,Chain.basis,clock,free,axis]

theorem sphere_mem :
    ∃ e : Rods, e.Admissible ∧ e.h ≠ 0 ∧ e.diagram = ([(0,1)],[(1,0)],1) := by
  refine ⟨ball.rods,Exterior.recover (e := ball) ⟨?_,?_,?_,⟨0,0,?_,?_,?_,?_,?_⟩,?_⟩ signs.1 signs.2 rfl rfl rfl,one_ne_zero,?_⟩
  · simp [ball,Chain.lattice,Side.lattice,axisEnd]
  · simp [ball,Chain.lattice,Side.lattice,axisEnd]
  · simp [ball,axisEnd,Chain.inside]
  · exact zero_le_one
  · exact axis_end _ _
  · simpa only [neg_zero] using! axis_end (1,0) (0,1)
  · simp [ball,axisEnd]
  · intro X hx hy
    simp [ball,axisEnd] at hx hy
    have h₀ : X ≠ 0 := by intro he; apply hy; simp [he]
    have h₁ : 1-X ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have h₂ : X-1 ≠ 0 := sub_ne_zero.mpr hx
    norm_num [Exterior.paired,Exterior.inverseFrame,toInverse,Chain.matrix,ball,axisEnd,Chain.form,
      Entry.eval,Chain.puncture,Chain.entry,Chain.own,Chain.opp,clock,free,axis,
      Matrix.det_fin_three,Matrix.adjugate_fin_three,Matrix.ext_iff,Fin.forall_fin_succ]
    all_goals repeat' apply And.intro
    all_goals field_simp; ring
  · simp [ball,axisEnd]
  · norm_num [Rods.diagram,Exterior.rods,ball,axisEnd,index]

end Example

end TruthMines.Results.VacuumLens
