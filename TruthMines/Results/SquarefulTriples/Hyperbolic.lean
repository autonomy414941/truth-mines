module

public import TruthMines.Results.SquarefulTriples.Null

/-!
# An integral hyperbolic plane

A null vector in a basis pairs to one with another vector after
normalization. A parity adjustment by the remaining unit gives a
second null vector. These span the hyperbolic plane.
-/

@[expose] public section

namespace SquarefulTriples.Ternary

variable {f : Form} {L : Ternary f} {p q r : Coord}

structure Pair (L : Ternary f) (p q r : Coord) : Prop extends L.Frame p q r where
  iso : f.pairing p p = 0
  cross : f.pairing p q = f.index
  ortho : f.pairing p r = 0

lemma pair (L : Ternary f) : ∃ p q r, L.Pair p q r := by
  obtain ⟨p,q,r,h,hp⟩ := L.null
  obtain ⟨a,ha⟩ := L.integral h.left h.mid
  obtain ⟨b,hb⟩ := L.integral h.left h.right
  obtain ⟨d,hd⟩ := L.integral h.mid h.mid
  obtain ⟨e,he⟩ := L.integral h.mid h.right
  obtain ⟨g,hg⟩ := L.integral h.right h.right
  let x := a*g-b*e
  let y := b*d-a*e
  have hid : x*a-y*(-b) = 1 := by
    have hu := h.signed
    rw [gram,hp,ha,hb,hd,he,hg] at hu
    apply mul_left_cancel₀ (pow_ne_zero 3 f.index_pos.ne')
    unfold x y
    linear_combination -hu
  refine ⟨_,_,_,h.transform (show (x*a-y*(-b))^2 = 1 by rw [hid,one_pow]),hp,?_,?_⟩
  · rw [f.pairing_lin,ha,hb]
    linear_combination f.index * hid
  · rw [f.pairing_lin,ha,hb]
    ring

namespace Pair

lemma unit (h : L.Pair p q r) : f.pairing r r = f.index := by
  have hd := h.toFrame.signed
  rw [gram,h.iso,h.cross,h.ortho] at hd
  apply mul_left_cancel₀ (pow_ne_zero 2 f.index_pos.ne')
  linear_combination -hd

lemma even (h : L.Pair p q r) :
    ∃ v k, L.Pair p v r ∧ f.pairing v v = 2*k*f.index := by
  obtain ⟨d,hd⟩ := L.integral h.mid h.mid
  obtain ⟨e,he⟩ := L.integral h.mid h.right
  by_cases h2 : d % 2 = 0
  · refine ⟨q,d/2,h,?_⟩
    rw [hd,mul_comm,show 2*(d/2) = d by omega]
  · have hh : L.Frame p (q.lin r 1 1) r := by
      simpa only [show r.lin q 1 1 = q.lin r 1 1 by ext <;> simp [Coord.lin,add_comm]] using
        (h.toFrame.swap.shear_right 1).swap
    refine ⟨_,(d+1)/2+e,⟨hh,h.iso,?_,h.ortho⟩,?_⟩
    · rw [f.pairing_lin,h.cross,h.ortho]
      ring
    · rw [f.pairing_quad,h.unit,hd,he]
      have ht : 2*((d+1)/2) = d+1 := by omega
      linear_combination -f.index * ht

lemma make_null (h : L.Pair p q r) : ∃ v, L.Pair p v r ∧ f.pairing v v = 0 := by
  obtain ⟨v,k,h',hv⟩ := h.even
  refine ⟨_,⟨h'.toFrame.shear (-k),h'.iso,?_,h'.ortho⟩,?_⟩
  · rw [f.pairing_lin,h'.iso,h'.cross]
    ring
  · rw [f.pairing_quad,hv,f.pairing_symm v p,h'.iso,h'.cross]
    ring

end Pair

structure Hyperbolic (L : Ternary f) (p q r : Coord) : Prop extends L.Pair p q r where
  null : f.pairing q q = 0
  perp : f.pairing q r = 0

theorem hyperbolic (L : Ternary f) : ∃ p q r, L.Hyperbolic p q r := by
  obtain ⟨p,q,r,h⟩ := L.pair
  obtain ⟨v,h',hv⟩ := h.make_null
  obtain ⟨k,hk⟩ := L.integral h'.mid h'.right
  refine ⟨_,_,_,⟨(h'.toFrame.swap.shear (-k)).swap,h'.iso,h'.cross,?_⟩,hv,?_⟩
  · rw [f.pairing_lin,h'.iso,h'.ortho]
    ring
  · rw [f.pairing_lin,f.pairing_symm v p,h'.cross,hk]
    ring

end SquarefulTriples.Ternary
