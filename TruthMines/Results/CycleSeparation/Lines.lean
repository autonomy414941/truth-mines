module

public import TruthMines.Results.CycleSeparation.TileRates
public import TruthMines.Results.CycleSeparation.Recolor

/-!
# Extending a singleton side

A line of these pieces is an ordinary one-dimensional packing problem
on its varying side, with the same two pairs on every cross-section.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

namespace Strip

variable {G : Type} (r : Strip) (p : Word G)

def face (x : Letter G) (b c : Bool) : Word (Letter G) :=
  fun i => tri x (place p (r.order 1) (pair (some r.y) r.y' b))
    (place p (r.order 2) (pair (some r.z) (some r.z') c)) (r.order.symm i)

def crossSection (x : Letter G) : Room G := fun w => ∃ b c, w = r.face p x b c

def headLetter : Letter G := some (p (r.order 0),r.x)

theorem head_eq (b c : Bool) :
    r.face p (r.headLetter p) b c =
      put p (point r.tip (fun a => tri false b c (r.order.symm a))) := by
  funext i
  obtain ⟨i,rfl⟩ := r.order.surjective i
  simp only [face, put, point, tip, Equiv.symm_apply_apply]
  fin_cases i <;> rfl

theorem face_inj {x y : Letter G} {b c d e : Bool}
    (h : r.face p x b c = r.face p y d e) : x = y ∧ b = d ∧ c = e := by
  have hx := congrFun h (r.order 0)
  have hy := congrFun h (r.order 1)
  have hz := congrFun h (r.order 2)
  simp only [face, Equiv.symm_apply_apply] at hx hy hz
  exact ⟨hx, pair_inj r.hy (place_inj p (r.order 1) hy),
    pair_inj (Option.some_injective V |>.ne r.hz) (place_inj p (r.order 2) hz)⟩

def row {I : Type} (f : I → Letter G) : Room G :=
  fun w => ∃ a, r.crossSection p (f a) w

private def stretch (x : Bool → Letter G) : Brick (Letter G) :=
  fun i b => r.face p (x b) b b i

private theorem stretch_point (x : Bool → Letter G) (w : Word Bool) :
    point (r.stretch p x) w =
      r.face p (x (w (r.order 0))) (w (r.order 1)) (w (r.order 2)) := by
  funext i
  obtain ⟨i,rfl⟩ := r.order.surjective i
  simp only [point, stretch, face, Equiv.symm_apply_apply]
  fin_cases i <;> rfl

theorem row_rate {I : Type} {q : ℝ} (f : I → Letter G) (hf : Function.Injective f)
    (h : Full I q) : Rate (r.row p f) q := by
  obtain ⟨nq,c,hc,h⟩ := h
  refine ⟨nq,c,hc,fun T _ => ?_⟩
  obtain ⟨C,hC⟩ := h T
  let L : Code (r.row p f) T := {
    I := C.I
    finite := inferInstance
    box i t := r.stretch p (f ∘ C.box i t ())
    fits i t w := ⟨_,_,_,r.stretch_point p _ w⟩
    sep := by
      intro i j w z he
      simp only [stretch_point] at he
      have ha := fun t => r.face_inj p (he t)
      obtain ⟨ij,hw⟩ := C.sep i j (fun t _ => w t (r.order 0)) (fun t _ => z t (r.order 0))
        (fun t => funext fun _ => hf (ha t).1)
      refine ⟨ij,?_⟩
      funext t a
      obtain ⟨a,rfl⟩ := r.order.surjective a
      fin_cases a
      · exact congrFun (congrFun hw t) ()
      · exact (ha t).2.1
      · exact (ha t).2.2 }
  exact ⟨L,hC⟩

end Strip

end TruthMines.Results.CycleSeparation
