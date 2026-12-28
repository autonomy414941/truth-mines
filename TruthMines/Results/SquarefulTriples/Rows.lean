module

public import TruthMines.Results.SquarefulTriples.Coordinates

/-!
# Norms of the rows and the positive component of the cone
-/

@[expose] public section

namespace SquarefulTriples

namespace Coord

def rowY (p q r : Coord) : Coord := ⟨p.y,q.y,r.y⟩

def rowZ (p q r : Coord) : Coord := ⟨p.z,q.z,r.z⟩

lemma act_y (p q r u : Coord) : (p.act q r u).y = (p.rowY q r).dot u := by
  rw [act_dot]
  rfl

lemma act_z (p q r u : Coord) : (p.act q r u).z = (p.rowZ q r).dot u := by
  rw [act_dot]
  rfl

lemma dot_pos_iff {l u : Coord} (hl : l.cone < 0) (hz : 0 < l.z) (hu : u.cone = 0) :
    0 < l.dot u ↔ 0 < u.z := by
  have he : (l.x*u.x+l.y*u.y)^2 + (l.x*u.y-l.y*u.x)^2 =
      (l.cone+l.z^2)*u.z^2 := by
    unfold cone at hu ⊢
    linear_combination (l.x^2+l.y^2) * hu
  by_cases h : u.z = 0
  · rw [h] at he ⊢
    unfold dot
    rw [h]
    constructor <;> intro ha <;> nlinarith [sq_nonneg (l.x*u.y-l.y*u.x)]
  have lt : (l.x*u.x+l.y*u.y)^2 < (l.z*u.z)^2 := by
    linarith [sq_nonneg (l.x*u.y-l.y*u.x),mul_neg_of_neg_of_pos hl (sq_pos_of_ne_zero h)]
  unfold dot
  constructor
  · intro hp
    by_contra! hz'
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hz.le hz']
  · intro hp
    nlinarith [mul_pos hz hp]

end Coord

namespace Ternary.Standard

variable {f : Form} {L : Ternary f} {p q r : Coord} (h : L.Standard p q r)
include h

lemma norm_y : (p.rowY q r).cone = (f.a : ℤ)*f.c := by
  have hd := h.dual ⟨p.y,q.y,-r.y⟩
  have he : p.act q r ⟨p.y,q.y,-r.y⟩ = ⟨0,(f.a : ℤ)*f.c,0⟩ := by
    apply h.toFrame.separate
    · rw [hd.1]
      simp only [Form.index,Form.pairing]
      ring
    · rw [hd.2.1]
      simp only [Form.index,Form.pairing]
      ring
    · rw [hd.2.2]
      simp only [Form.index,Form.pairing]
      ring
  have hy := congrArg Coord.y he
  rw [Coord.act_y] at hy
  simp only [Coord.cone,Coord.dot,Coord.rowY] at *
  linear_combination hy

lemma norm_z : (p.rowZ q r).cone = -(f.a : ℤ)*f.b := by
  have hd := h.dual ⟨p.z,q.z,-r.z⟩
  have he : p.act q r ⟨p.z,q.z,-r.z⟩ = ⟨0,0,-(f.a : ℤ)*f.b⟩ := by
    apply h.toFrame.separate
    · rw [hd.1]
      simp only [Form.index,Form.pairing]
      ring
    · rw [hd.2.1]
      simp only [Form.index,Form.pairing]
      ring
    · rw [hd.2.2]
      simp only [Form.index,Form.pairing]
      ring
  have hz := congrArg Coord.z he
  rw [Coord.act_z] at hz
  simp only [Coord.cone,Coord.dot,Coord.rowZ] at *
  linear_combination hz

lemma positive {u : Coord} (hr : 0 < r.z) (hu : u.cone = 0) :
    0 < (p.act q r u).z ↔ 0 < u.z := by
  rw [Coord.act_z]
  refine Coord.dot_pos_iff (l := p.rowZ q r) ?_ hr hu
  rw [h.norm_z,neg_mul]
  have := f.ha
  have := f.hb
  exact neg_neg_of_pos (by positivity)

end Ternary.Standard
end SquarefulTriples
