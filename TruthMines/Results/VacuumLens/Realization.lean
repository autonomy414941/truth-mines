module

public import TruthMines.Results.VacuumLens.Match
public import TruthMines.Results.VacuumLens.Divisor

/-!
# Building genuine rational matrices from factored examples
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology
open scoped Matrix

namespace Chain
variable {A B : Chain} {h j k u v : ℝ}

@[expose] def Signs (A B : Chain) (h : ℝ) : Prop :=
  let d := A.slots B h
  ∀ a ∈ A.toSide.poles h B.toSide, 0 <
    if a=0 then (if h=0 then (d.second h).trace else -(d.residue A.toSide B.toSide h a).trace)
    else (d.residue A.toSide B.toSide h a).trace

private noncomputable def expansion (hc : A.central h B) :
    Expansion (A.toSide.poles h B.toSide) h A.offset (A.matrix h B) where
  D := (A.slots B h).second h
  R := (A.slots B h).residue A.toSide B.toSide h
  extra hh := by ext i j; simp [Slots.second,Slots.lead,hh]
  value X _ i j := by rw [← slot_matrix hc]; rfl

theorem Signs.limit (p : A.Signs B h) (hc : A.central h B)
    {a : ℝ} (ha : a ∈ A.toSide.poles h B.toSide) : poleSign h a (A.matrix h B) := by
  have ht := ((expansion hc).leading ha).trace
  by_cases he : a=0
  · subst a
    by_cases hh : h=0
    · refine ⟨_,p _ ha,?_⟩
      simpa [hh,expansion,Expansion.top,weight] using ht
    refine ⟨_,p _ ha,?_⟩
    simpa [hh,expansion,Expansion.top,weight] using ht.neg
  refine ⟨_,p _ ha,?_⟩
  simpa [he,expansion,Expansion.top,weight] using ht

theorem Boundary.data (p : A.Boundary h B j k) (q : B.Boundary h A u v) (hh : 0 ≤ h)
    (hp : A.Signs B h) : EndData A.toSide h B.toSide (A.matrix h B) (B.matrix h A) j k A.α := by
  let d := expansion p.pole
  refine ⟨p.tip_mem,p.horizon_mem,p.bounds,p.positive,?_,d.clears (Side.zero q.horizon_mem),
    fun _ ha => hp.limit p.pole ha,d.infinity,p.mass,p.spin_free,p.spin_axis,p.axis,
    ?_,?_,?_,?_,p.period⟩
  · intro x _
    ext i j
    rw [Matrix.transpose_apply,matrix_entry,matrix_entry,form_symm]
  · intro i hi
    have ht := (p.bounds _ (mem_erase.mp hi).2).1.lt_of_ne (mem_erase.mp hi).1.symm
    rw [← p.lapse _ hi]
    exact opposite_time hh ht fun x hx => (q.bounds x hx).1
  · intro ht
    simp only [matrix_test]
    exact p.time ht
  · intro ht
    simp only [matrix_test]
    exact p.mixed ht
  · intro ht
    simp only [matrix_test]
    exact p.angle ht

end Chain

namespace Exterior
variable {e : Exterior}

theorem recover (p : e.Admissible) (l : e.A.Signs e.B e.h) (r : e.B.Signs e.A e.h)
    (ha : e.A.α = 1) (hb : e.B.α = 1) (hc : e.A.δ = 1) :
    e.rods.Admissible := by
  obtain ⟨hl,hr,hn,⟨j,k,s⟩,b⟩ := p
  refine ⟨hl,hr,hn,e.A.matrix e.h e.B,e.B.matrix e.h e.A,j,k,⟨s.length,
    by simpa only [ha,rods,Angles.smooth] using s.left.data s.right s.length l,
    by simpa only [hb,rods,Angles.smooth] using s.right.data s.left s.length r,s.orientation,?_⟩,?_⟩
  · intro x hx
    obtain ⟨ha,hb⟩ := Side.off.mp hx
    exact s.matrices x ha hb
  · intro ht
    have he : e.rods.neighbour (e.A.matrix e.h e.B) = e.neighbour := by
      funext X
      simp only [rods,Rods.neighbour,neighbour,Chain.matrix_test]
    have ht' : e.rods.Balance (e.A.matrix e.h e.B) e.A.α e.A.δ :=
      ⟨by rw [he]; exact (b ht).first,by rw [he]; exact (b ht).next⟩
    rwa [ha,hc] at ht'

end Exterior

end TruthMines.Results.VacuumLens
