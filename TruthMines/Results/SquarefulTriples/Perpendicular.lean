module

public import TruthMines.Results.SquarefulTriples.ShortFrame

/-!
# Splitting off a vector of signed norm plus or minus one
-/

@[expose] public section

namespace SquarefulTriples.Ternary

variable {f : Form} {L : Ternary f} {p q r : Coord} {e : ℤ}

structure Perp (L : Ternary f) (p q r : Coord) (e : ℤ) : Prop extends L.Frame p q r where
  unit : e^2 = 1
  norm : f.pairing p p = e*f.index
  lzero : f.pairing p q = 0
  rzero : f.pairing p r = 0

lemma Frame.perp (h : L.Frame p q r) (he : e^2 = 1)
    (hp : f.pairing p p = e*f.index) : ∃ v w, L.Perp p v w e := by
  obtain ⟨a,ha⟩ := L.integral h.left h.mid
  obtain ⟨b,hb⟩ := L.integral h.left h.right
  refine ⟨_,_,((h.shear (-a*e)).swap.shear (-b*e)).swap,he,hp,?_,?_⟩
  · rw [f.pairing_lin,hp,ha]
    linear_combination -a*f.index * he
  · rw [f.pairing_lin,hp,hb]
    linear_combination -b*f.index * he

lemma Perp.det₂ (h : L.Perp p q r e) :
    f.pairing q q * f.pairing r r - f.pairing q r ^ 2 = -e*f.index^2 := by
  have hd := h.toFrame.signed
  rw [h.norm,h.lzero,h.rzero,gram] at hd
  apply mul_left_cancel₀ f.index_pos.ne'
  linear_combination e * hd - f.index * (f.pairing q q * f.pairing r r -
    f.pairing q r ^ 2) * h.unit

lemma neg_perp_nonneg (h : f.pairing p p < 0) (hz : f.pairing p q = 0) :
    0 ≤ f.pairing q q := by
  have ha := mul_nonneg (Int.natCast_nonneg f.a) (sq_nonneg (p.z*q.x-q.z*p.x))
  have hb := mul_nonneg (Int.natCast_nonneg f.b) (sq_nonneg (p.z*q.y-q.z*p.y))
  have hp : p.z ≠ 0 := by
    intro he
    unfold Form.pairing at h
    rw [he] at h
    linarith [mul_nonneg (Int.natCast_nonneg f.a) (sq_nonneg p.x),
      mul_nonneg (Int.natCast_nonneg f.b) (sq_nonneg p.y)]
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hp)
  have hc := mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg q.z)
  unfold Form.pairing at hc hz ⊢
  linear_combination ha + hb + hc - 2*p.z*q.z*hz

lemma Perp.positive (h : L.Perp p q r (-1)) : 0 < f.pairing q q := by
  apply lt_of_le_of_ne (neg_perp_nonneg (by rw [h.norm]; linarith [f.index_pos]) h.lzero)
  intro he
  have hd := h.det₂
  rw [← he] at hd
  nlinarith [f.index_pos,sq_nonneg (f.pairing q r)]

lemma Perp.shear (h : L.Perp p q r e) (k : ℤ) : L.Perp p (r.lin q 1 k) q e :=
  ⟨(h.toFrame.shear_right k).swap,h.unit,h.norm,by rw [f.pairing_lin,h.lzero,h.rzero]; ring,
    h.lzero⟩

end SquarefulTriples.Ternary
