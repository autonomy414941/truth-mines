module

public import TruthMines.Results.VacuumLens.Slots
public import TruthMines.Results.VacuumLens.Form
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evaluation of the signed expansion in either spectral coordinate
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology
open scoped Matrix

namespace Slots

/-- Cofactors are indexed by the union of the two sets of positions.
Splitting the sum counts the central point on each side at h=0,
with the two signs fixed by the confluent factorization. -/
theorem sum_residue (d : Slots) (A B : Side) (h X : ℝ) (i j : Fin 3) :
    (∑ a ∈ A.poles h B, d.residue A B h a i j/(X-a)) =
      (∑ a ∈ A.sites, d.own a i*d.own a j/(X-a)) +
      (∑ b ∈ B.sites, (if b=h then -1 else 1)*d.opp b i*d.opp b j/(X-(h-b))) := by
  let s := B.sites.image (fun b => h-b)
  have hf (a : ℝ) : a ∈ s ↔ h-a ∈ B.sites := by
    simp only [s,mem_image]
    refine ⟨?_,fun ha => ⟨_,ha,sub_sub_cancel _ _⟩⟩
    rintro ⟨b,hb,rfl⟩
    simpa
  have hh : {a ∈ A.poles h B | a ∈ A.sites} = A.sites := by
    ext; simp [Side.poles]
  have ht : {a ∈ A.poles h B | h-a ∈ B.sites} = s := by
    ext a; simp only [mem_filter,← hf]
    exact and_iff_right_of_imp (fun ha => mem_union_right _ ha)
  simp only [residue,Matrix.of_apply,add_div,ite_div,zero_div,sum_add_distrib,
    ← sum_filter,hh,ht]
  congr 1
  unfold s
  rw [sum_image]
  · simp only [sub_sub_cancel]
  · exact fun _ _ _ _ he => sub_right_inj.mp he

/-- Matrix represented by the slots in a single frame. -/
@[expose] noncomputable def eval (d : Slots) (A B : Side) (h X : ℝ) : Mat :=
  Matrix.of fun i j =>
    affine A.offset X i j + (∑ a ∈ A.poles h B, d.residue A B h a i j/(X-a)) +
    d.second h i j/X^2

theorem value (d : Slots) (A B : Side) (h X : ℝ) (i j : Fin 3) :
    d.eval A B h X i j = affine A.offset X i j +
    (∑ a ∈ A.sites, d.own a i*d.own a j/(X-a)) +
    (∑ b ∈ B.sites, (if b=h then -1 else 1)*d.opp b i*d.opp b j/(X-(h-b))) +
    d.lead h i*d.lead h j/(X*(X-h)) := by
  simp only [eval,Matrix.of_apply,d.sum_residue,second,add_assoc]
  by_cases hh : h=0 <;> simp [lead,hh,sq]

@[expose] noncomputable def join (d e : Slots) (A : Side) (h : ℝ) (l : Angles) : Chain where
  angles := l
  toSide := A
  lead := ⟨d.lead h 0,d.lead h 1,d.lead h 2⟩
  time a := d.own a 0
  axis a := d.own a 2
  free a := d.own a 1
  oppAxis a := e.opp a 2
  oppFree a := e.opp a 1
  jump := e.opp h 0

theorem centered (d e : Slots) (A B : Side) (h : ℝ) (l r : Angles) :
    (d.join e A h l).central h (e.join d B h r) := by
  by_cases hh : h=0 <;> simp [Chain.central,join,lead,hh]

end Slots

namespace Chain
open Test

@[expose] def basis : Fin 3 → Test := ![clock,Test.free,Test.axis]

theorem matrix_entry (A B : Chain) (h X : ℝ) (i j : Fin 3) :
    A.matrix h B X i j = A.form h B (basis i) (basis j) X := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact form_symm _ _ _ _ _ _

theorem matrix_test (A B : Chain) (h X : ℝ) (P Q : Test) :
    test (A.matrix h B X) P Q = A.form h B P Q X := by
  rw [form_basis]
  rfl

@[expose] noncomputable def slots (A B : Chain) (h : ℝ) : Slots where
  own a i := A.own (basis i) a
  opp b i := B.opp h (basis i) b

private theorem slots_lead {A B : Chain} {h : ℝ} (hc : A.central h B) (i : Fin 3) :
    (A.slots B h).lead h i = A.puncture (basis i) := by
  unfold central at hc
  fin_cases i <;> by_cases hh : h=0 <;>
    simp [Slots.lead,slots,basis,own,opp,puncture,hc,hh,clock,Test.free,Test.axis]

private theorem part (A : Side) (X : ℝ) (i j : Fin 3) :
    affine A.offset X i j = -((basis i).f*(basis j).f)*X +
      ((basis i).t*(basis j).t+A.offset*((basis i).f*(basis j).f)) := by
  fin_cases i <;> fin_cases j <;> simp [basis,clock,Test.free,Test.axis,affine]
  ring

theorem slot_matrix {A B : Chain} {h : ℝ} (hc : A.central h B) (X : ℝ) :
    (A.slots B h).eval A.toSide B.toSide h X = A.matrix h B X := by
  ext i j
  rw [Slots.value,slots_lead hc,slots_lead hc,matrix_entry,part A.toSide]
  rfl

end Chain

namespace Slots
open Chain Test

variable {d : Slots} {B : Side} {h : ℝ} (e : Slots) (A : Side)

variable {l r : Angles}

private theorem own_at (d e : Slots) (A : Side) (h x : ℝ) (i : Fin 3) :
    (d.join e A h l).own (basis i) x = d.own x i := by
  fin_cases i <;> simp [join,Chain.own,basis,clock,Test.free,Test.axis]

private theorem opp_at (p : d.supported B h) {x : ℝ} (hx : x ∈ B.sites) (i : Fin 3) :
    (e.join d B h r).opp h (basis i) x = d.opp x i := by
  have he : (if x=h then d.opp h 0 else 0) = d.opp x 0 := by
    split
    · next hh => rw [hh]
    · next hn => exact (p _ (mem_erase.mpr ⟨hn,hx⟩)).symm
  fin_cases i <;> simp [Chain.opp,join,basis,clock,Test.free,Test.axis,he]

private theorem lead_at (d e : Slots) (A : Side) (h : ℝ) (i : Fin 3) :
    (d.join e A h l).puncture (basis i) = d.lead h i := by
  fin_cases i <;> simp [join,Chain.puncture,basis,clock,Test.free,Test.axis]

theorem joined (p : d.supported B h) (X : ℝ) :
    (d.join e A h l).matrix h (e.join d B h r) X = d.eval A B h X := by
  ext i j
  rw [Chain.matrix_entry,Slots.value,Chain.part A]
  simp only [form,Entry.eval,entry,own_at,lead_at]
  apply congrArg (· + _)
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [opp_at e p hx,opp_at e p hx]

end Slots

end TruthMines.Results.VacuumLens
