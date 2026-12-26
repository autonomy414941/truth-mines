module

public import TruthMines.Results.WilsonSlabOverlap.Axis
public import TruthMines.Results.WilsonSlabOverlap.Line
public import TruthMines.Results.WilsonSlabOverlap.SquareEstimate

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

/-- The last spatial coordinate carries the list of square probes. -/
structure Plane where
  a : Fin 4
  c : Fin 4
  d : Fin 4
  ha : 0 < a
  hd : 0 < d
  hac : a < c
  hda : d ≠ a
  hdc : d ≠ c

theorem Plane.hc (o : Plane) : 0 < o.c := o.ha.trans o.hac

variable {n : ℕ}

def width (o : Plane) (x y : Site n) : ℕ :=
  max (axisDist (x o.a) (y o.a)) (axisDist (x o.c) (y o.c))

def separate (o : Plane) (x y : Site n) := 5 ≤ width o x y

@[simp] theorem width_self (o : Plane) (x : Site n) : width o x x = 0 := by simp [width]

theorem width_symm (o : Plane) (x y : Site n) : width o x y = width o y x := by
  rw [width,width,axis_symm (x o.a),axis_symm (x o.c)]

theorem width_tri [NeZero n] (o : Plane) (x y z : Site n) :
    width o x z ≤ width o x y + width o y z := by
  unfold width
  exact max_le ((axis_tri _ (y o.a) _).trans
    (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((axis_tri _ (y o.c) _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem width_column (o : Plane) (z x : Site n) (k : ℕ) :
    width o z (reach x o.d k) = width o z x := by
  simp only [width,reach_other _ o.hda,reach_other _ o.hdc]

theorem width_upper (o : Plane) (z x : Site n) :
    width o z (shiftSite x 0) = width o z x := by
  simp only [width,shift_other _ o.ha.ne,shift_other _ o.hc.ne]

theorem shift_axis_le (x : Site n) (a c : Fin 4) :
    axisDist (x c) (shiftSite x a c) ≤ 1 := by
  by_cases he : a = c
  · subst c
    rw [shift_at]
    exact axis_le (x:=x a) (y:=x a + 1) (k:=-1) (by simp)
  · simp [shift_other _ he]

theorem width_step (o : Plane) (x : Site n) (a : Fin 4) :
    width o x (shiftSite x a) ≤ 1 :=
  max_le (shift_axis_le ..) (shift_axis_le ..)

theorem width_shift [NeZero n] (o : Plane) (z x : Site n) (a : Fin 4) :
    width o z (shiftSite x a) ≤ width o z x + 1 :=
  (width_tri o z x _).trans (Nat.add_le_add_left (width_step o x a) _)

open WilsonGradient

theorem face_axis (p : Face n) (i a : Fin 4) :
    axisDist (p.1.1 a) ((plaquetteEdge p i).1 a) ≤ 1 := by
  fin_cases i
  · exact (axis_self _).le.trans (Nat.zero_le _)
  · exact shift_axis_le p.1.1 p.1.2.1 a
  · exact shift_axis_le p.1.1 p.1.2.2 a
  · exact (axis_self _).le.trans (Nat.zero_le _)

theorem face_width (o : Plane) (p : Face n) (i : Fin 4) :
    width o p.1.1 (plaquetteEdge p i).1 ≤ 1 :=
  max_le (face_axis ..) (face_axis ..)

theorem across_face [NeZero n] (o : Plane) (p : Face n) (i j : Fin 4) :
    width o (plaquetteEdge p i).1 (plaquetteEdge p j).1 ≤ 2 :=
  (width_tri o _ p.1.1 _).trans
    (Nat.add_le_add (by rw [width_symm]; exact face_width o p i) (face_width o p j))

end TruthMines.Results.WilsonSlabOverlap
