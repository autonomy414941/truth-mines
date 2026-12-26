module

public import TruthMines.Results.CycleSeparation.Check

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

open TruthMines.Results.TriangularPacking.Tile

namespace Check

def openCenter (x y z : Small) : Bool :=
  (x.isSome || y.isSome || z.isSome) &&
    (x.isNone || y.isNone || z.isNone || x.getD 0 + y.getD 0 + z.getD 0 != 0)

def openNormal (x y z : Small) : Bool :=
  openCenter x y z && (x.isSome || y.isSome) && (x.isSome || z.isSome) &&
    (y.isSome || z.isSome)

def openJoint (x y z : Joint) : Bool :=
  match x, y, z with
  | some (false,_), some (true,_), some (false,_) => true
  | _, _, _ =>
    x.all (fun v => !v.1) && y.all (fun v => !v.1) && z.all (fun v => !v.1) &&
      openNormal (x.map Prod.snd) (y.map Prod.snd) (z.map Prod.snd)

theorem inCenter (x y z : Small) (h : openCenter x y z) : Center (tri x y z) := by
  simp only [openCenter, Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_ne_none,
    Option.isNone_iff_eq_none, bne_iff_ne] at h
  constructor
  · rcases h.1 with (p|p)|p
    · exact ⟨0,p⟩
    · exact ⟨1,p⟩
    · exact ⟨2,p⟩
  · intro l
    rw [sum_tri]
    exact (((h.2.resolve_left (by
      rintro ((p|p)|p)
      · exact l 0 p
      · exact l 1 p
      · exact l 2 p))))

theorem inNormal (x y z : Small) (h : openNormal x y z) : Normal (tri x y z) := by
  simp only [openNormal, Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_ne_none] at h
  refine ⟨inCenter x y z h.1.1.1, ?_⟩
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp [tri] at hi hj ⊢ <;> tauto

theorem inJoint (x y z : Joint) (h : openJoint x y z) : Combined (tri x y z) := by
  unfold openJoint at h
  split at h
  · exact Or.inr ⟨_,_,_,rfl⟩
  simp only [Bool.and_eq_true] at h
  refine Or.inl ⟨_,inNormal _ _ _ h.2,?_⟩
  have inv (u : Joint) (hu : u.all fun v => !v.1) :
      u = (u.map Prod.snd).map (fun v => (false,v)) := by
    rcases u with _|⟨(_|_),v⟩ <;> first | rfl | contradiction
  funext i
  fin_cases i
  · exact inv _ h.1.1.1
  · exact inv _ h.1.1.2
  · exact inv _ h.1.2

def jointRow (s : Bool) : Row 17 := ((0,1), (9,if s then 8 else 10), (0,1))

theorem reserve_eq (s : Bool) : toBrick joint (jointRow s) = reserved s := by
  funext i b
  fin_cases i <;> cases b <;> cases s <;> rfl

def verifySupply (l : List (Row 17)) (s : Bool)
    (h : l.all full) (sep : l.Pairwise (fun p q => separated p q = true))
    (ok : l.all (checkAll openJoint joint)) (dis : l.all fun p => separated p (jointRow s)) :
    Supply (Remains s) l.length :=
  boxes joint_inj l h sep (fun p hp w =>
    ⟨check_all inJoint (List.all_eq_true.mp ok _ hp) w,fun z => by
      rw [← reserve_eq]
      exact disjoint joint_inj (List.all_eq_true.mp dis _ hp) w z⟩)

end Check

end TruthMines.Results.CycleSeparation
