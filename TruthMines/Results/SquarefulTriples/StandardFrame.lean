module

public import TruthMines.Results.SquarefulTriples.Hyperbolic

/-!
# Integral identification with the standard Pythagorean cone
-/

@[expose] public section

namespace SquarefulTriples

lemma Form.pairing_left (f : Form) (p q r : Coord) (a b : ℤ) :
    f.pairing (p.lin q a b) r = a * f.pairing p r + b * f.pairing q r := by
  rw [f.pairing_symm,f.pairing_lin,f.pairing_symm r p,f.pairing_symm r q]

namespace Ternary

variable {f : Form} {L : Ternary f} {p q r : Coord}

/-- A basis of the lattice on which the form becomes the index times
the ordinary Pythagorean form. -/
structure Standard (L : Ternary f) (p q r : Coord) : Prop extends L.Frame p q r where
  pp : f.pairing p p = f.index
  qq : f.pairing q q = f.index
  rr : f.pairing r r = -f.index
  pq : f.pairing p q = 0
  pr : f.pairing p r = 0
  qr : f.pairing q r = 0

lemma Hyperbolic.standard (h : L.Hyperbolic p q r) :
    L.Standard (p.lin r 1 1) (q.lin r 1 (-1)) ((p.lin q 1 (-1)).lin r 1 1) := by
  have hp := L.combine h.left h.right 1 1
  have hq := L.combine h.mid h.right 1 (-1)
  have hr := L.combine (L.combine h.left h.mid 1 (-1)) h.right 1 1
  have hqp : f.pairing q p = f.index := (f.pairing_symm _ _).trans h.cross
  have hrq : f.pairing r q = 0 := (f.pairing_symm _ _).trans h.perp
  have hrp : f.pairing r p = 0 := (f.pairing_symm _ _).trans h.ortho
  have hd : (p.lin r 1 1).vol (q.lin r 1 (-1)) ((p.lin q 1 (-1)).lin r 1 1) =
      -p.vol q r := by unfold Coord.vol Coord.lin; ring
  refine ⟨⟨hp,hq,hr,by rw [hd,neg_sq,h.det]⟩,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [Form.pairing_left,Form.pairing_lin,h.iso,h.cross,h.ortho,h.null,
      h.perp,h.toPair.unit,hqp,hrq,hrp] <;> ring

lemma Standard.orient (h : L.Standard p q r) : ∃ w, L.Standard p q w ∧ 0 < w.z := by
  have hz : r.z ≠ 0 := by
    intro hz
    have hu := h.rr
    rw [Form.pairing,hz] at hu
    linarith [f.index_pos,mul_nonneg (Int.natCast_nonneg f.a) (sq_nonneg r.x),
      mul_nonneg (Int.natCast_nonneg f.b) (sq_nonneg r.y)]
  rcases lt_or_gt_of_ne hz with hn|hn
  · have hd : p.vol q (r.lin q (-1) 0) = -p.vol q r := by
      unfold Coord.vol Coord.lin
      ring
    refine ⟨r.lin q (-1) 0,⟨⟨h.left,h.mid,L.combine h.right h.mid _ _,
      by rw [hd,neg_sq,h.det]⟩,h.pp,h.qq,?_,h.pq,?_,?_⟩,?_⟩
    · rw [f.pairing_quad,h.rr]
      ring
    · rw [f.pairing_lin,h.pr]
      ring
    · rw [f.pairing_lin,h.qr]
      ring
    · simp [Coord.lin,hn]
  · exact ⟨r,h,hn⟩

theorem standard (L : Ternary f) : ∃ p q r, L.Standard p q r ∧ 0 < r.z := by
  obtain ⟨p,q,r,h⟩ := L.hyperbolic
  exact ⟨_,_,h.standard.orient⟩

end Ternary
end SquarefulTriples
