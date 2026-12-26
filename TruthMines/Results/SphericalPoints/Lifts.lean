module

public import TruthMines.Results.SphericalPoints.Encoding
public import TruthMines.Results.SphericalPoints.FrameAction

/-!
# Integral lifts, orbits and freeness
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {s : Signature} {e : Equation} {f g : Chart s e}
variable {u v : ℤ × ℤ} {x y : Slot → ℤ}

def Lift (f : Chart s e) (u : ℤ × ℤ) (x : Slot → ℤ) : Prop :=
  ∃ (M : Frame) (y : Slot → ℤ), M.u = u ∧ Encodes (f.move M) x y

lemma Encodes.lift (h : Encodes f x y) : Lift f (1,0) x :=
  ⟨Frame.base,y,rfl,by rw [Chart.move_base]; exact h⟩

namespace Lift

lemma primitive (h : Lift f u x) : IsCoprime u.1 u.2 := by
  obtain ⟨M,_,rfl,_⟩ := h
  exact M.cop

lemma relation (h : Lift f u x) : Relation s e.A x := by
  obtain ⟨_,_,_,he⟩ := h
  exact he.relation

lemma coordinates (h : Lift f u x) (i : Slot) :
    coords s f.F (liftVec ℚ u) i = x i := by
  obtain ⟨M,_,rfl,he⟩ := h
  exact (slice_zero _ _ _ _).symm.trans (he.value i)

lemma real (h : Lift f u x) (i : Slot) :
    coords s (f.over ℝ) (liftVec ℝ u) i = x i := by
  rw [Chart.values, h.coordinates, Rat.cast_intCast]

lemma unique (h : Lift f u x) (h' : Lift f u y) : x = y := by
  funext i
  exact Int.cast_injective ((h.coordinates i).symm.trans (h'.coordinates i))

lemma move (h : Lift f u x) (P : Frame) : Lift (f.move P) (P.inv.apply u) x := by
  obtain ⟨M,y,rfl,he⟩ := h
  exact ⟨P.inv.mul M,y,rfl,by rw [Chart.move_mul, Frame.cancel_mul]; exact he⟩

lemma act {P : Frame} (h : Lift (f.move P) u x) : Lift f (P.apply u) x := by
  obtain ⟨M,y,rfl,he⟩ := h
  exact ⟨P.mul M,y,rfl,by rwa [← Chart.move_mul]⟩

theorem transport (h : Lift f u x) (h' : Lift g v x) (hp : Primitive s e x)
    (hn : x .a ≠ 0) : ∃ P : Frame, f.move P = g ∧ P.apply v = u := by
  obtain ⟨M,y,rfl,hy⟩ := h
  obtain ⟨N,z,rfl,hz⟩ := h'
  obtain ⟨a,ha⟩ := hy.match_chart hz hp hn
  refine ⟨(M.mul (shear a)).mul N.inv,?_,?_⟩
  · rw [← Chart.move_mul, ← Chart.move_mul, ha, Chart.move_mul, Frame.mul_inv,
      Chart.move_base]
  · rw [← Frame.mul_u, Frame.mul_assoc, Frame.inv_mul, Frame.mul_base, Frame.mul_u]
    exact M.apply_left

theorem free (h : Lift f u x) (hn : x .a ≠ 0) {P : Frame}
    (hs : f.move P = f) (ht : P.apply u = u) : P = Frame.base := by
  obtain ⟨M,y,rfl,hy⟩ := h
  obtain ⟨a,ha⟩ := Frame.same (M := M) (N := P.mul M) ht
  have he : (f.move M).move (shear a) = f.move M := by
    rw [Chart.move_mul, ← ha, ← Chart.move_mul, hs]
  have hz := hy.fixed hn he
  rw [hz, show shear 0 = Frame.base from rfl, Frame.mul_base] at ha
  have hh := congrArg (fun N => Frame.mul N M.inv) ha
  simpa using hh

end Lift

end SphericalPoints
