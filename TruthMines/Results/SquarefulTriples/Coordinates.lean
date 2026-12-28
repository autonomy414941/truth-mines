module

public import TruthMines.Results.SquarefulTriples.StandardFrame
public import TruthMines.Results.SquarefulTriples.Content

/-!
# Integral coordinates in an orthogonal frame
-/

@[expose] public section

namespace SquarefulTriples

namespace Coord

def act (p q r u : Coord) : Coord :=
  (p.lin q u.x u.y).lin r 1 u.z

def dot (p q : Coord) := p.x*q.x + p.y*q.y + p.z*q.z

lemma act_dot (p q r u : Coord) :
    p.act q r u = ⟨dot ⟨p.x,q.x,r.x⟩ u,dot ⟨p.y,q.y,r.y⟩ u,dot ⟨p.z,q.z,r.z⟩ u⟩ := by
  ext <;> simp only [act,lin,dot] <;> ring

def cone (u : Coord) := u.x^2 + u.y^2 - u.z^2

lemma act_scale (p q r u : Coord) (k : ℤ) :
    p.act q r (u.scale k) = (p.act q r u).scale k := by
  ext <;> simp only [act,lin,scale] <;> ring

end Coord

namespace Ternary

variable {f : Form} {L : Ternary f} {p q r : Coord}

lemma Frame.mem_act (h : L.Frame p q r) (u : Coord) : L.mem (p.act q r u) :=
  L.combine (L.combine h.left h.mid _ _) h.right _ _

lemma Frame.separate (h : L.Frame p q r) {u v : Coord}
    (h₁ : f.pairing p u = f.pairing p v) (h₂ : f.pairing q u = f.pairing q v)
    (h₃ : f.pairing r u = f.pairing r v) : u = v := by
  have hd : p.vol q r ≠ 0 := by
    intro hz
    have := h.det
    rw [hz] at this
    nlinarith [f.index_pos]
  have ha : (f.a : ℤ) ≠ 0 := by exact_mod_cast f.ha.ne'
  have hb : (f.b : ℤ) ≠ 0 := by exact_mod_cast f.hb.ne'
  have hc : (f.c : ℤ) ≠ 0 := by exact_mod_cast f.hc.ne'
  unfold Form.pairing at *
  ext
  · apply mul_left_cancel₀ (mul_ne_zero hd ha)
    unfold Coord.vol
    linear_combination (q.y*r.z-q.z*r.y)*h₁ + (r.y*p.z-r.z*p.y)*h₂ + (p.y*q.z-p.z*q.y)*h₃
  · apply mul_left_cancel₀ (mul_ne_zero hd hb)
    unfold Coord.vol
    linear_combination (q.z*r.x-q.x*r.z)*h₁ + (r.z*p.x-r.x*p.z)*h₂ + (p.z*q.x-p.x*q.z)*h₃
  · apply mul_left_cancel₀ (mul_ne_zero hd hc)
    unfold Coord.vol
    linear_combination (q.y*r.x-q.x*r.y)*h₁ + (r.y*p.x-r.x*p.y)*h₂ + (p.y*q.x-p.x*q.y)*h₃

namespace Standard

variable (h : L.Standard p q r)
include h

lemma dual (u : Coord) :
    f.pairing p (p.act q r u) = f.index*u.x ∧
    f.pairing q (p.act q r u) = f.index*u.y ∧
    f.pairing r (p.act q r u) = -f.index*u.z := by
  have hqp := (f.pairing_symm q p).trans h.pq
  have hrp := (f.pairing_symm r p).trans h.pr
  have hrq := (f.pairing_symm r q).trans h.qr
  simp only [Coord.act,Form.pairing_lin,h.pp,h.qq,h.rr,h.pq,h.pr,h.qr,hqp,hrp,hrq]
  constructor
  · ring
  constructor <;> ring

lemma inj : Function.Injective (p.act q r) := by
  intro u v he
  have hd := h.dual u
  rw [he] at hd
  exact Coord.ext (mul_left_cancel₀ f.index_pos.ne' (hd.1.symm.trans (h.dual v).1))
    (mul_left_cancel₀ f.index_pos.ne' (hd.2.1.symm.trans (h.dual v).2.1))
    (mul_left_cancel₀ (neg_ne_zero.mpr f.index_pos.ne') (hd.2.2.symm.trans (h.dual v).2.2))

lemma onto {v : Coord} (hv : L.mem v) : ∃ u, p.act q r u = v := by
  obtain ⟨x,hx⟩ := L.integral h.left hv
  obtain ⟨y,hy⟩ := L.integral h.mid hv
  obtain ⟨z,hz⟩ := L.integral h.right hv
  have hd := h.dual ⟨x,y,-z⟩
  refine ⟨_,h.toFrame.separate (hd.1.trans hx.symm) (hd.2.1.trans hy.symm) ?_⟩
  rw [hd.2.2,hz]
  simp

lemma isometry (u : Coord) : f.value (p.act q r u) = f.index * u.cone := by
  have he (v : Coord) : f.value v = f.pairing v v := by
    unfold Form.value Form.pairing
    ring
  rw [he]
  conv_lhs => arg 2; unfold Coord.act
  rw [Form.pairing_left,Form.pairing_left,(h.dual u).1,(h.dual u).2.1,(h.dual u).2.2]
  unfold Coord.cone
  ring

end Standard
end Ternary
end SquarefulTriples
