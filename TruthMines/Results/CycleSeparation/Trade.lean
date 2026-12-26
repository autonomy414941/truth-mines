module

public import TruthMines.Results.CycleSeparation.Lines

/-!
# Two blocks for an exchange

Change one high label by h, then change a second by h to get back
to sum zero. Use the ordinary block at the intermediate triple and
the regular block at the final triple. They differ in just the
second high label.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

variable {G : Type} [AddCommGroup G]

def shift (p : Word G) (a : D) (h : G) : Word G :=
  fun i => p i + if i = a then h else 0

theorem shift_total (p : Word G) (a : D) (h : G) :
    tot (shift p a h) = tot p + h := by simp [tot,shift,sum_add_distrib]

namespace Strip

variable (r : Strip) (p : Word G) (h : G)

def mid := shift p (r.order 0) h
def last := shift (r.mid p h) (r.order 1) h

def patch : Room G := fun w => small (r.last p h) w ∨ pureRoom (r.mid p h) w

theorem mid_sum (hp : tot p = 0) : tot (r.mid p h) = h := by simp [mid,shift_total,hp]

theorem last_sum (hp : tot p = 0) (hh : h+h = 0) : tot (r.last p h) = 0 := by
  simp [last,shift_total,r.mid_sum p h hp,hh]

def send (a : D) : Joint → Letter G :=
  Option.map fun t => if t.1 then (r.last p h (r.order a) + h, r.extra t.2)
    else (r.last p h (r.order a), r.color a t.2)

theorem send_inj (nh : h ≠ 0) (a : D) : Function.Injective (r.send p h a) := by
  rintro (_|⟨(_|_),x⟩) (_|⟨(_|_),y⟩) eq <;> simp [send, nh, eq_comm (a := (r.last p h) _)] at *
  · exact r.color_inj _ eq
  · exact r.extra_inj eq

private theorem send_regular {u : Word Small} (hu : Normal u) :
    small (r.last p h) (act r.order (r.send p h) (inside u)) := by
  have hc := r.color_normal hu
  refine ⟨r.recolor u ∘ r.order.symm, ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := hc.1.1
    exact ⟨r.order i,by simpa only [Function.comp_apply, Equiv.symm_apply_apply]⟩
  · intro hn
    have hu' : Plain (r.recolor u) := fun i =>
      by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hn (r.order i)
    simpa only [Function.comp_apply] using
      (r.order.symm.sum_comp (fun i => (r.recolor u i).getD 0)).trans_ne (hc.1.2 hu')
  · intro i j hi hj
    exact r.order.symm.injective (hc.2 _ _ hi hj)
  · funext i
    simp [act,send,inside,put,place,recolor,Option.map_map,Function.comp_def]

private theorem send_outside (char : h+h = 0) (x y z : V) :
    pureRoom (r.mid p h) (act r.order (r.send p h)
      (tri (some (false,x)) (outside y) (some (false,z)))) := by
  refine ⟨tri (some (r.color 0 x)) (some (r.extra y)) (some (r.color 2 z)) ∘ r.order.symm,
    ?_, ?_⟩
  · intro a
    obtain ⟨i,rfl⟩ := r.order.surjective a
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    fin_cases i <;> simp [tri]
  · funext i
    obtain ⟨i,rfl⟩ := r.order.surjective i
    fin_cases i <;> simp [act, send, tri, outside, put, place, last, shift, add_assoc, char]

theorem send_patch (char : h+h = 0) (w : Word Joint) (hw : Combined w) :
    r.patch p h (act r.order (r.send p h) w) := by
  rcases hw with ⟨u,hu,rfl⟩ | ⟨x,y,z,rfl⟩
  · exact .inl (r.send_regular p h hu)
  · exact .inr (r.send_outside p h char x y z)

end Strip

end TruthMines.Results.CycleSeparation
