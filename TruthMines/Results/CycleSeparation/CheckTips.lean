module

public import TruthMines.Results.CycleSeparation.Conditions

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

open TruthMines.Results.TriangularPacking.Tile Check

namespace Check

abbrev Pattern := Fin 6 × Fin 8 × Fin 8 × Fin 9 × Fin 8 × Fin 8

def orient (r : Fin 6) : D ≃ D :=
  match r with
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  | 4 => (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | _ => Equiv.swap 0 2

def edges (r : Pattern) : Word (Edge 9) :=
  let (t,x,y,b,z,c) := r
  fun i => tri (x.castSucc,x.castSucc) (y.castSucc,b) (z.castSucc,c.castSucc)
    ((orient t).symm i)

def short (r : Pattern) : Row 9 := (edges r 0, edges r 1, edges r 2)

def legal (r : Pattern) : Bool :=
  let (_,_,y,b,z,c) := r
  some (vector y) != dec b && vector z != vector c

def decode (r : Pattern) (h : legal r) : Strip := by
  obtain ⟨t,x,y,b,z,c⟩ := r
  simp only [legal, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨orient t, vector x, vector y, dec b, vector z, vector c, h.1, h.2⟩

private theorem dec_small (x : Fin 8) : dec x.castSucc = some (vector x) := by
  simp [dec, x.isLt.ne]

theorem decode_eq (r : Pattern) (h : legal r) : (decode r h).tip = toBrick dec (short r) := by
  obtain ⟨t,x,y,b,z,c⟩ := r
  have E (i : D) (a : Bool) :
      (decode (t,x,y,b,z,c) h).tip i a =
        dec (side (edges (t,x,y,b,z,c) i) a) := by
    simp only [Strip.tip, decode, edges]
    generalize (orient t).symm i = j
    fin_cases j <;> cases a <;> simp [side, pair, tri, dec_small]
  funext i a
  rw [E]
  fin_cases i <;> rfl

theorem verifyDesign (cs : List (Row 9)) (rs : List Pattern)
    (nc : cs.length = 34) (nr : rs.length = 96)
    (hc : cs.all full) (pc : cs.Pairwise (fun p q => separated p q = true))
    (vc : cs.all (checkAll openCenter dec))
    (hr : rs.all legal)
    (pr : rs.Pairwise (fun p q => separated (short p) (short q) = true))
    (vr : rs.all fun r => checkAll openCenter dec (short r))
    (cr : cs.all (fun c => rs.all fun r => separated c (short r))) : Nonempty Design := by
  let c := boxes dec_inj cs hc pc (P := Center)
    (fun p hp => check_all inCenter (List.all_eq_true.mp vc p hp))
  let r (i : Fin 96) := rs.get (i.cast nr.symm)
  have mem (i) : r i ∈ rs := rs.get_mem _
  let strip (i) := decode (r i) (List.all_eq_true.mp hr _ (mem i))
  let cube : Supply Center 34 :=
    ⟨fun i => c.box (i.cast nc.symm), fun i => c.fits (i.cast nc.symm), by
      intro i j w z e
      obtain ⟨ij,wz⟩ := c.sep _ _ _ _ e
      exact ⟨Fin.ext (congrArg (@Fin.val cs.length) ij),wz⟩⟩
  have sh (i) : (strip i).tip = toBrick dec (short (r i)) := decode_eq _ _
  refine ⟨cube, strip, ?_, ?_, ?_⟩
  · intro i w
    rw [sh]
    exact check_all inCenter (List.all_eq_true.mp vr _ (mem i)) w
  · intro i j w z eq
    rw [sh, sh] at eq
    rcases lt_trichotomy i j with ij|ij|ji
    · exact (disjoint dec_inj (List.pairwise_iff_get.mp pr (i.cast nr.symm)
        (j.cast nr.symm) ij) w z eq).elim
    · exact ij
    · exact (disjoint dec_inj (List.pairwise_iff_get.mp pr (j.cast nr.symm)
        (i.cast nr.symm) ji) z w eq.symm).elim
  · intro i j w z
    rw [sh]
    exact disjoint dec_inj (List.all_eq_true.mp
      (List.all_eq_true.mp cr _ (cs.get_mem (i.cast nc.symm))) _ (mem j)) w z

end Check

end TruthMines.Results.CycleSeparation
